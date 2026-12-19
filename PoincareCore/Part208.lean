/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PoincareCore.Part204
import PoincareCore.Part203
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => AddCircle
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => Continuous
local notation:max "Qg" => IsCompact
local notation:max "Qh" => EuclideanSpace
local notation:max "Qi" => Diffeomorph
local notation:max "Qj" => ContinuousOn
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
open Poincare.Geometry.Euclidean Poincare.Geometry.Manifold
private abbrev E2 := Qh Real (Fin 2)
private abbrev E3 := Qh Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem qyA
    {v : E3} (hv : ‖v‖ = 1)
    (A : Qi 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞) :
    ∃ γ : S1 → Hemisphere.Plane v,
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ ∧
      A '' sphere (0 : Hemisphere.Plane v) 1 = range γ := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro h; simp [h] at hv)).repr
  let j := J.symm.toContinuousLinearEquiv.toDiffeomorph.trans A
  let γ : S1 → Hemisphere.Plane v := fun p => j p
  have hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ := by
    apply bj0
      (j.contMDiff.comp (fun p => contMDiff_coe_sphere (n := 1) p))
      (j.injective.comp Subtype.val_injective)
    intro p
    change Injective (mfderiv (𝓡 1) 𝓘(Real, Hemisphere.Plane v)
      (j ∘ fun p : S1 => (p : E2)) p)
    rw [mfderiv_comp p (j.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_coe_sphere (n := 1) (m := ∞) p).mdifferentiableAt (by simp))]
    exact (j.mfderivToContinuousLinearEquiv (by simp) (p : E2)).injective.comp
      (by convert! injective_mvfderiv_subtypeVal_sphere (n := 1) p)
  refine ⟨γ, hγ, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨J y, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, J.norm_map]
      exact mem_sphere_zero_iff_norm.mp hy
    · change A (J.symm (J y)) = A y
      rw [J.symm_apply_apply]
  · rintro ⟨p, rfl⟩
    refine ⟨J.symm p, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, J.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp p.property
theorem zRq
    {v : E3} (hv : ‖v‖ = 1) (a b : Real) (hab : a < b)
    (u w : Real) (hu : 0 < u) (hw : 0 < w)
    (A B : Qi 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 =
      B '' sphere (0 : Hemisphere.Plane v) 1) :
    ∃ F : Qi (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 =
        (agE hv a (-u) (neg_ne_zero.mpr hu.ne') A ''
          ah3 v) ∪
        ((fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
          (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1)) ∪
        (agE hv b w hw.ne' B '' ah3 v) := by
  obtain ⟨γ, hγ, hA⟩ := qyA hv A
  have hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ := fq.symm.trans hA
  obtain ⟨D, iJn, zRr, fjV⟩ :=
    mvg hv γ hγ A B hA hB hab hw
  obtain ⟨F, hF⟩ := j7c hv a b hab.le u w hu hw A
  let L := agE hv a (-u) (neg_ne_zero.mpr hu.ne') A ''
    ah3 v
  let C := (fun z : Real × Hemisphere.Plane v => z.1 • v + (A z.2 : E3)) ''
    (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1)
  have hDL : D '' L = L :=
    qyz hv le_rfl hu A D iJn
  have hDC : D '' C = C := by
    calc
      D '' C = id '' C := by
        apply image_congr
        rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
        have hmem : A x ∈ range γ := by rw [← hA]; exact ⟨x, hx, rfl⟩
        obtain ⟨p, hp⟩ := hmem
        change D (t • v + (A x : E3)) = t • v + (A x : E3)
        rw [← hp]
        exact zRr t p
      _ = C := image_id _
  refine ⟨F.trans D.symm, ?_⟩
  apply D.injective.image_injective
  change D '' ((D.symm ∘ F) '' sphere (0 : E3) 1) = D '' _
  rw [image_comp, image_image]
  simp only [D.apply_symm_apply]
  rw [image_union, image_union, hDL, hDC, fjV]
  simpa only [image_id', L, C, ah3] using hF
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Z" => (Set.preimage (Prod.snd : (ℝ × ℝ) → ℝ) ({0} : Set ℝ))
theorem aaoW
    {X ι κ : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (T : P3 ≃ᴬ[ℝ] V3)
    {W B : Set P2} {a b : P2}
    (hW : c8 ℝ W {a, b})
    (hab : a.1 < b.1) (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ z ∈ W, 0 ≤ z.2) (df6 : W ∩ Z = {a, b})
    (hB : c8 P2 B (segment ℝ a b ∪ W))
    {U : Set X} (hU : IsOpen U)
    (bx7 : ∀ z ∈ B, T (z, 0) ∈ Q.target ∧ Q.symm (T (z, 0)) ∈ U)
    {Sigma edge : Set X} {u v : X}
    (kO : Disjoint W ((fun z : P2 => Q.symm (T (z, 0))) ⁻¹' Sigma))
    (kS : ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ a b) ∩
      Sigma = {u, v})
    (huv : u ≠ v)
    (dmA : ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ a b) ⊆ edge)
    (gQV : ∀ x ∈ edge ∩ Q.source,
      (T.symm (Q x)).1 ∈ Z ∧ (T.symm (Q x)).2 = 0)
    (hfinite : (edge ∩ Sigma).Finite)
    (untouched : κ → Set X) (auI : ∀ i, Disjoint U (untouched i)) :
    ∃ (D : Set P2) (F : X ≃ₜ X) (C : Set X),
      Qg D ∧ c8 P2 D (frontier D) ∧ B ⊆ D ∧
      a ∈ frontier D ∧ b ∈ frontier D ∧
      W ⊆ D ∧ segment ℝ a b ⊆ D ∧
      W \ {a, b} ⊆ interior D ∧ segment ℝ a b \ {a, b} ⊆ interior D ∧
      D ∩ Z = segment ℝ a b ∧
      Qg C ∧ C ⊆ U ∧
      (∃ r : ℝ, 0 < r ∧ C = (Q.symm ∘ T) '' (D ×ˢ Icc (-r) r) ∧
        T '' (D ×ˢ Icc (-r) r) ⊆ Q.target) ∧
      (∀ y ∉ C, F y = y) ∧ (∀ y ∉ U, F y = y) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn F id (edge \ ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ a b)) ∧
      F '' edge = (edge \ ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ a b)) ∪
        ((fun z : P2 => Q.symm (T (z, 0))) '' W) ∧
      edge ∩ (F.symm '' Sigma) = (edge ∩ Sigma) \ ({u, v} : Set X) ∧
      (edge ∩ (F.symm '' Sigma)).ncard = (edge ∩ Sigma).ncard - 2 ∧
      (∀ i, untouched i ∩ (F.symm '' Sigma) = untouched i ∩ Sigma) ∧
      (∀ i, (untouched i ∩ (F.symm '' Sigma)).ncard = (untouched i ∩ Sigma).ncard) := by
  let V : Set P2 := (fun z => T (z, 0)) ⁻¹' (Q.target ∩ Q.symm ⁻¹' U)
  have hV : IsOpen V := (Q.isOpen_inter_preimage_symm hU).preimage
    (T.continuous.comp (continuous_id.prodMk continuous_const))
  have hBV : B ⊆ V := fun z hz => bx7 z hz
  obtain ⟨D, hcompact, hD, hDV, hBD, haD, hbD, hWD, hwD, cPv, cib, bJ2⟩ :=
    aaph hW hab ha hb hup df6 hB hV hBV
  have hab' : a ≠ b := fun h => hab.ne (congrArg Prod.fst h)
  have hw : c8 ℝ (segment ℝ a b) {a, b} := by
    have hh := bNe zero_lt_one
      (ContinuousAffineMap.lineMap a b) (AffineMap.lineMap_injective ℝ hab').injOn
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using hh
  obtain ⟨axis, mJ, aapi, aapj⟩ :=
    hw.e0f hW hab' hab'
  have hfix : ∀ x : segment ℝ a b,
      (x : P2) ∈ ({a, b} : Set P2) → (axis x : P2) = x := by
    intro x hx
    rcases hx with hx | hx
    · exact ((aapi x).mpr hx).trans hx.symm
    · exact ((aapj x).mpr hx).trans hx.symm
  have mDX : segment ℝ a b \ {a, b} ⊆ D \ frontier D :=
    cib.trans (hD.aYn rfl).subset
  have eBD : W \ {a, b} ⊆ D \ frontier D :=
    cPv.trans (hD.aYn rfl).subset
  have hzero : ∀ z ∈ D, T (z, 0) ∈ Q.target ∧ Q.symm (T (z, 0)) ∈ U :=
    fun z hz => hDV hz
  obtain ⟨F, C, aJy⟩ := aaow e he Q hQ T
    hD hw hW hab' haD hbD hwD hWD mDX eBD axis mJ hfix bJ2
    hU hzero kO kS huv dmA gQV hfinite untouched auI
  exact ⟨D, F, C, hcompact, hD, hBD, haD, hbD, hWD, hwD, cPv, cib, bJ2, aJy⟩
end PoincareMT.aY
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Filter
open scoped _root_.Topology
theorem qMO
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (J P T : SimplicialComplex ℝ V3)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (hPJ : P.space ⊆ J.space)
    (hJB : J.space ⊆ B.target)
    (hcard : ∀ a ∈ P.faces, a.card ≤ 3)
    (aeu : Disjoint P.space T.vertices)
    (alO : ∀ a ∈ T.faces, a.card = 2 →
      (P.space ∩ convexHull ℝ (a : Set V3)).Finite)
    {t : Finset V3} (ht : t ∈ T.faces) (ht3 : t.card = 3)
    (htJ : convexHull ℝ (t : Set V3) ⊆ interior J.space)
    (S : Set X) (hlocal : ∀ x ∈ J.space, B.symm x ∈ S ↔ x ∈ P.space)
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint S D)
    {C : Set V3} (hC : IsClosed C) (cW : frontier J.space ⊆ C)
    (hcover : ∀ x ∈ P.space ∩ C ∩ convexHull ℝ (t : Set V3),
      ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
        ∃ Q : Finset (AffineSubspace ℝ V3),
          (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ L ∈ Q, y ∈ L)
    {Ω : Set V3} (hΩ : IsOpen Ω)
    (hCΩ : P.space ∩ C ∩ convexHull ℝ (t : Set V3) ⊆ Ω)
    (height : V3 →ᵃ[ℝ] ℝ)
    (ju : ∀ x, height x = 0 ↔ x ∈ affineSpan ℝ (t : Set V3))
    (a5d : ∀ w ∈ P.space, w ∈ interior J.space →
      ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
        w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)))
    (l7 : ∀ w ∈ (P.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3))) ∩ Ω,
      (∃ u v : V3, u ≠ w ∧ v ≠ w ∧ segment ℝ w u ∩ segment ℝ w v ⊆ {w} ∧
        ∀ᶠ x in 𝓝 w, x ∈ P.space ∩ {y | height y = 0} ↔
          x ∈ segment ℝ w u ∪ segment ℝ w v) ∧
      w ∈ closure (P.space ∩ {x | height x < 0}) ∧
      w ∈ closure (P.space ∩ {x | 0 < height x}))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P₀ : SimplicialComplex ℝ V3) (H : aCl J.space P₀.space ε)
      (A G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W₀ : Set V3) (W : Set X),
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧ A.space ⊆ J.space ∧
      (∀ a ∈ A.faces, a.card ≤ 3) ∧
      G.faces.Finite ∧ G.space = A.space ∩ convexHull ℝ (t : Set V3) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      IsOpen W₀ ∧ C ⊆ W₀ ∧
      (∀ τ, EqOn (H.map τ) id W₀) ∧
      (∀ τ, H.map τ '' P.space ∩ W₀ = P.space ∩ W₀) ∧
      Disjoint A.space T.vertices ∧
      (∀ a ∈ T.faces, a.card ≤ 2 →
        (A.space ∩ convexHull ℝ (a : Set V3)).Finite) ∧
      (∀ a ∈ A.faces,
        convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set V3) ∪ (t : Set V3)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
              (convexHull ℝ (t : Set V3))) ∧
      (∀ x ∈ B.target, dQ (B.symm x) = B.symm (H.map 1 x)) ∧
      EqOn dQ id (B.symm '' J.space)ᶜ ∧ EqOn dQ id (B.symm '' P₀.space) ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, B.symm x ∈ dQ '' S ↔ x ∈ A.space) ∧
      IsOpen W ∧ D ⊆ W ∧ EqOn dQ id W ∧ dQ '' S ∩ W = S ∩ W ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      ∀ w ∈ A.space ∩ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)),
        w ∈ closure (A.space ∩ {x | height x < 0}) ∧
          w ∈ closure (A.space ∩ {x | 0 < height x}) := by
  have hJc := J.adC hJ
  let Z := C ∪ (J.space ∩ B.symm ⁻¹' D)
  have hZ : IsClosed Z := hC.union
    ((B.symm.continuousOn.mono hJB).preimage_isClosed_of_isClosed hJc.isClosed hD)
  have iMs : ∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set V3),
      ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
        ∃ Q : Finset (AffineSubspace ℝ V3),
          (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ L ∈ Q, y ∈ L := by
    rintro x ⟨⟨hxP, hxZ⟩, hxt⟩
    rcases hxZ with hxC | hxD
    · exact hcover x ⟨⟨hxP, hxC⟩, hxt⟩
    · exact (disjoint_left.mp hSD ((hlocal x hxD.1).mpr hxP) hxD.2).elim
  have hZΩ : P.space ∩ Z ∩ convexHull ℝ (t : Set V3) ⊆ Ω := by
    rintro x ⟨⟨hxP, hxZ⟩, hxt⟩
    rcases hxZ with hxC | hxD
    · exact hCΩ ⟨⟨hxP, hxC⟩, hxt⟩
    · exact (disjoint_left.mp hSD ((hlocal x hxD.1).mpr hxP) hxD.2).elim
  obtain ⟨P₀, H, A, G, W₀, hP₀, aGq, hA, hAs, hAc,
      hG, hGs, hGc, hW₀, gQY, nT, acP, hAv, hAe, hpos, hdegree, ajv⟩ :=
    SimplicialComplex.aaoG
      J P T hJ hP hT hcv hPJ hcard aeu alO ht ht3 htJ hZ
      (cW.trans subset_union_left) hΩ hZΩ height ju iMs a5d l7 hε
  obtain ⟨dQ, gr6, dHN, mDV, b28, bYB, ciI⟩ :=
    mDW e he B hB J hJ hJB
      (aGq.trans hPJ) H S P.space hlocal
  have hAJ : A.space ⊆ J.space := by
    rintro x hx
    obtain ⟨p, hp, rfl⟩ := hAs.subset hx
    exact (H.carrier 1).subset ⟨p, hPJ hp, rfl⟩
  let W := (B.source ∩ B ⁻¹' W₀) ∪ (B.symm '' J.space)ᶜ
  have hW : IsOpen W := (B.isOpen_inter_preimage hW₀).union
    (hJc.image_of_continuousOn (B.symm.continuousOn.mono hJB)).isClosed.isOpen_compl
  have hDW : D ⊆ W := by
    intro y hyD
    by_cases hyJ : y ∈ B.symm '' J.space
    · obtain ⟨x, hxJ, rfl⟩ := hyJ
      exact Or.inl ⟨B.map_target (hJB hxJ), by
        change B (B.symm x) ∈ W₀
        rw [B.right_inv (hJB hxJ)]
        exact gQY (Or.inr ⟨hxJ, hyD⟩)⟩
    · exact Or.inr hyJ
  have cD1 : EqOn dQ id W := by
    intro y hy
    rcases hy with ⟨hyB, iMt⟩ | aoF
    · have h := gr6 (B y) (B.map_source hyB)
      simpa only [B.left_inv hyB, nT 1 iMt, id_eq] using h
    · exact dHN aoF
  refine ⟨P₀, H, A, G, dQ, W₀, W, hP₀, aGq, hA, hAs, hAJ, hAc,
    hG, hGs, hGc, hW₀, subset_union_left.trans gQY, nT, acP,
    hAv, hAe, hpos, gr6, dHN, mDV, b28, bYB, ?_,
    hW, hDW, cD1, ?_, hdegree, ajv⟩
  · intro x hx
    simpa only [hAs] using ciI x hx
  · ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxW⟩
      have hyx' : y = x := dQ.injective (hyx.trans (cD1 hxW).symm)
      exact ⟨hyx' ▸ hy, hxW⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨⟨x, hx, cD1 hxW⟩, hxW⟩
end PoincareMT.aY
end
section
open Set Metric
namespace OpenPartialHomeomorph
private theorem qMF
    {X E : Type*} [Qb X]
    [Qc E] [Qe ℝ E]
    (H : Qa X E) {P : Set X} (ell : E →ᴬ[ℝ] ℝ)
    (hpos : ∀ y ∈ H.source, y ∈ P ↔ 0 < ell (H y))
    {x : X} (hxH : x ∈ H.source) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ P) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp H.open_target (H x) (H.map_source hxH)
  let U := H.source ∩ H ⁻¹' ball (H x) r
  let T := ball (H x) r ∩ (ell : E → ℝ) ⁻¹' Ioi 0
  have hT : T ⊆ H.target := fun _ hy => hball hy.1
  have hconn : IsPreconnected T :=
    ((convex_ball (H x) r).inter
      (Convex.affine_preimage ell.toAffineMap (convex_Ioi (0 : ℝ)))).isPreconnected
  have himage : U ∩ P = H.symm '' T := by
    apply Subset.antisymm
    · rintro y ⟨⟨hyH, azk⟩, hyP⟩
      exact ⟨H y, ⟨azk, (hpos y hyH).mp hyP⟩, H.left_inv hyH⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hyH := H.map_target (hT hy)
      refine ⟨⟨hyH, ?_⟩, (hpos _ hyH).mpr ?_⟩
      · change H (H.symm y) ∈ ball (H x) r
        rw [H.right_inv (hT hy)]
        exact hy.1
      · rw [H.right_inv (hT hy)]
        exact hy.2
  refine ⟨U, H.isOpen_inter_preimage isOpen_ball, ⟨hxH, mem_ball_self hr⟩, ?_⟩
  rw [himage]
  exact hconn.image _ (H.symm.continuousOn.mono hT)
end OpenPartialHomeomorph
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.aaoB
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {P : Set X}
    (he : j3 e P) {x : X} (hx : x ∈ P) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ interior P) := by
  by_cases hxB : x ∈ frontier P
  · obtain ⟨ell, v, H, hv, hxH, _, _, kF⟩ := he.halfspace x hxB
    have hi := H.mDM ell v hv kF
    exact H.qMF ell
      (fun y hy => (hi.apply_mem_iff hy).symm) hxH
  · have hxI := (mem_interior_iff_notMem_frontier hx).mpr hxB
    obtain ⟨j, hxj⟩ := he.cover x
    let H := (e j).restrOpen (interior P) isOpen_interior
    let ell : V3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ V3 1
    have hpos : ∀ y ∈ H.source, y ∈ interior P ↔ 0 < ell (H y) := by
      intro y hy
      exact iff_of_true hy.2 zero_lt_one
    exact H.qMF ell hpos ⟨hxj, hxI⟩
theorem j3.cDZ
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {P : Set X}
    (he : j3 e P) (hconn : IsConnected P) : IsConnected (interior P) := by
  refine ⟨closure_nonempty_iff.mp (he.aJn.symm ▸ hconn.nonempty), ?_⟩
  intro u v hu hv hcover c0i aZy
  have hdecomp : interior P = (interior P ∩ u) ∪ (interior P ∩ v) := by
    ext x
    constructor
    · intro hx
      exact (hcover hx).elim (fun hxu => Or.inl ⟨hx, hxu⟩) (fun hxv => Or.inr ⟨hx, hxv⟩)
    · exact fun hx => hx.elim And.left And.left
  have ldz : P ⊆ closure (interior P ∩ u) ∪ closure (interior P ∩ v) := by
    have hh := congrArg closure hdecomp
    rw [he.aJn, closure_union] at hh
    exact hh.subset
  obtain ⟨x, hxP, aaoC, aaoD⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected
    _ _ isClosed_closure isClosed_closure ldz
    (by obtain ⟨x, hx⟩ := c0i; exact ⟨x, interior_subset hx.1, subset_closure hx⟩)
    (by obtain ⟨x, hx⟩ := aZy; exact ⟨x, interior_subset hx.1, subset_closure hx⟩)
  obtain ⟨U, hU, hxU, hlocal⟩ := he.aaoB hxP
  obtain ⟨y, hyU, hyI, hyu⟩ := mem_closure_iff.mp aaoC U hU hxU
  obtain ⟨z, hzU, hzI, hzv⟩ := mem_closure_iff.mp aaoD U hU hxU
  obtain ⟨w, ⟨_, hwI⟩, hwu, hwv⟩ := hlocal u v hu hv
    (fun _ h => hcover h.2) ⟨y, ⟨hyU, hyI⟩, hyu⟩ ⟨z, ⟨hzU, hzI⟩, hzv⟩
  exact ⟨w, hwI, hwu, hwv⟩
end PoincareMT.aY
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem aaNZ
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {B S : Set E} (hB : c8 V3 B S)
    (d r : Bool → Set E) (hd : ∀ i, c8 P2 (d i) (r i))
    (hdS : ∀ i, d i ⊆ S) (hdis : Disjoint (d false) (d true)) :
    ∃ H : Ann ≃ₜ (S \ ((d false \ r false) ∪ (d true \ r true)) : Set E),
      H.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (H z : E) ∈ r false) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (H z : E) ∈ r true) ∧
      ((S \ ((d false \ r false) ∪ (d true \ r true))) ∩
        (d false ∪ d true) = r false ∪ r true) := by
  have aaN0 : (d true).Nonempty := (hd true).sdiff_nonempty.mono sdiff_subset
  have hout : (S \ d false).Nonempty := by
    obtain ⟨x, hx⟩ := aaN0
    exact ⟨x, hdS true hx, fun h => disjoint_left.mp hdis h hx⟩
  have o9 := hB.cc1 (by simp) (hd false) (hdS false) hout
  have hinner : d true ⊆ (S \ (d false \ r false)) \ r false := by
    intro x hx
    have hn : x ∉ d false := fun h => disjoint_left.mp hdis h hx
    exact ⟨⟨hdS true hx, fun h => hn h.1⟩, fun h => hn ((hd false).1 h)⟩
  obtain ⟨H, hH, hzero, hone⟩ :=
    dO.qVA (hd true) o9 hinner
  have heq : (S \ (d false \ r false)) \ (d true \ r true) =
      S \ ((d false \ r false) ∪ (d true \ r true)) := by
    ext x
    simp only [mem_sdiff, mem_union, not_or]
    tauto
  refine ⟨H.trans (Homeomorph.setCongr heq), hH.setCongr rfl heq,
    hzero, hone, ?_⟩
  ext x
  constructor
  · rintro ⟨⟨_, hx⟩, aaN1 | aaN2⟩
    · exact Or.inl (by by_contra hn; exact hx (Or.inl ⟨aaN1, hn⟩))
    · exact Or.inr (by by_contra hn; exact hx (Or.inr ⟨aaN2, hn⟩))
  · rintro (hx | hx)
    · have hd0 := (hd false).1 hx
      refine ⟨⟨hdS false hd0, ?_⟩, Or.inl hd0⟩
      rintro (h | h)
      · exact h.2 hx
      · exact disjoint_left.mp hdis hd0 h.1
    · have hd1 := (hd true).1 hx
      refine ⟨⟨hdS true hd1, ?_⟩, Or.inr hd1⟩
      rintro (h | h)
      · exact disjoint_left.mp hdis h.1 hd1
      · exact h.2 hx
theorem aaN3
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {B S : Set E} (hB : c8 V3 B S)
    (d r : Bool → Set E) (hd : ∀ i, c8 P2 (d i) (r i))
    (hdS : ∀ i, d i ⊆ S) (hdis : Disjoint (d false) (d true)) :
    ∃ (H : Ann ≃ₜ (S \ ((d false \ r false) ∪ (d true \ r true)) : Set E))
      (C : P2 × ℝ → E),
      H.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (H z : E) ∈ r false) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (H z : E) ∈ r true) ∧
      fF C (Ann ×ˢ I) ∧ InjOn C (Ann ×ˢ I) ∧
      MapsTo C (Ann ×ˢ I) B ∧
      (∀ z : Ann, C (z, 0) = H z) ∧
      (∀ z ∈ Ann ×ˢ I, C z ∈ S ↔ z.2 = 0) ∧
      (C '' (Ann ×ˢ I)) ∩ (d false ∪ d true) = r false ∪ r true ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ →
          IsOpen ((Subtype.val : B → E) ⁻¹'
            (C '' ((Ann \ {z | depth 8 z = -1 ∨ depth 8 z = 1}) ×ˢ Ico 0 ε))) := by
  obtain ⟨H, hH, hzero, hone, hinter⟩ :=
    aaNZ hB d r hd hdS hdis
  obtain ⟨c, HC, hHC, mLk, hcin, b7N, bJs, δ, hδ, aqC, hopen⟩ :=
    hB.qUI
  have hc : fF c (S ×ˢ I) := by
    obtain ⟨c0, hc0, aaN4⟩ := hHC
    exact hc0.congr (fun z hz => (aaN4 ⟨z, hz⟩).symm.trans (mLk ⟨z, hz⟩))
  have hci : InjOn c (S ×ˢ I) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (HC.injective (Subtype.ext
      ((mLk ⟨x, hx⟩).trans (hxy.trans (mLk ⟨y, hy⟩).symm))))
  have cVx := hH
  obtain ⟨f, hf, aeh⟩ := cVx
  have hfS (z : P2) (hz : z ∈ Ann) : f z ∈ S := by
    rw [← aeh ⟨z, hz⟩]
    exact (H ⟨z, hz⟩).property.1
  have hfi : InjOn f Ann := by
    intro x hx y hy hxy
    apply Subtype.mk.inj
    apply H.injective
    apply Subtype.ext
    exact (aeh ⟨x, hx⟩).trans (hxy.trans (aeh ⟨y, hy⟩).symm)
  have e05 := hf
  obtain ⟨K, hK, hKs, _⟩ := e05
  obtain ⟨J, _, hJ, hJs, _, _⟩ :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).aN8
  obtain ⟨P, hP, hPs, _⟩ := K.bwJ J hK hJ
  have cws : P.space = Ann ×ˢ I := by simpa only [hKs, hJs] using hPs
  have hfst : fF (Prod.fst : P2 × ℝ → P2) P.space :=
    (P.wY (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap).afb hP
  have hsnd : fF (Prod.snd : P2 × ℝ → ℝ) P.space :=
    (P.wY (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap).afb hP
  have lRM : fF (fun z : P2 × ℝ => f z.1) P.space :=
    hf.comp hfst (fun _ hz => (cws.subset hz).1)
  let a : P2 × ℝ → E × ℝ := fun z => (f z.1, z.2)
  have ha : fF a (Ann ×ˢ I) := cws ▸ lRM.prod_mk hsnd
  have haS : MapsTo a (Ann ×ˢ I) (S ×ˢ I) := fun z hz => ⟨hfS z.1 hz.1, hz.2⟩
  let C := c ∘ a
  have d5R (z : Ann) : C (z, 0) = H z :=
    (b7N (f z) (hfS z z.property)).trans (aeh z).symm
  have bao (z : P2 × ℝ) (hz : z ∈ Ann ×ˢ I) : C z ∈ S ↔ z.2 = 0 :=
    bJs (a z) (haS hz)
  refine ⟨H, C, hH, hzero, hone, hc.comp ha haS, ?_,
    fun z hz => hcin (haS hz), d5R, bao, ?_, δ, hδ, aqC, ?_⟩
  · intro z hz w hw hzw
    have heq := hci (haS hz) (haS hw) hzw
    have kJ : z.2 = w.2 := congrArg (Prod.snd : E × ℝ → ℝ) heq
    exact Prod.ext (hfi hz.1 hw.1 (congrArg Prod.fst heq)) kJ
  · ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      have hCS : C z ∈ S := hx.elim (fun h => hdS false h) (fun h => hdS true h)
      have ht := (bao z hz).mp hCS
      have hbase : C z = (H ⟨z.1, hz.1⟩ : E) := by
        calc
          C z = C (z.1, 0) := congrArg C (show z = (z.1, 0) from Prod.ext rfl ht)
          _ = (H ⟨z.1, hz.1⟩ : E) := d5R ⟨z.1, hz.1⟩
      apply hinter.subset
      exact ⟨hbase.symm ▸ (H ⟨z.1, hz.1⟩).property, hx⟩
    · intro hx
      have hx' := hinter.symm.subset hx
      obtain ⟨z, hz⟩ := H.surjective ⟨x, hx'.1⟩
      refine ⟨⟨(z, 0), ⟨z.property, by simp⟩, ?_⟩, hx'.2⟩
      exact (d5R z).trans (congrArg Subtype.val hz)
  · intro ε hε hεδ
    let T := d false ∪ d true
    have hTS : T ⊆ S := union_subset (hdS false) (hdS true)
    have ctR : Qg T := (hd false).isCompact.union (hd true).isCompact
    have hbad : IsClosed (c '' (T ×ˢ I)) :=
      ((ctR.prod isCompact_Icc).image_of_continuousOn
        (hc.continuousOn.mono (prod_mono hTS subset_rfl))).isClosed
    have sW (z : P2) (hz : z ∈ Ann) :
        f z ∉ T ↔ ¬ (depth 8 z = -1 ∨ depth 8 z = 1) := by
      have hr : f z ∈ T ↔ f z ∈ r false ∪ r true := by
        rw [← hinter]
        have hzH := (H ⟨z, hz⟩).property
        rw [aeh] at hzH
        exact ⟨fun h => ⟨hzH, h⟩, fun h => h.2⟩
      rw [hr, mem_union, ← aeh ⟨z, hz⟩, ← hzero ⟨z, hz⟩, ← hone ⟨z, hz⟩]
    have htime : Ico (0 : ℝ) ε ⊆ I := by
      intro t ht
      exact ⟨ht.1, le_trans (le_of_lt ht.2) (by linarith)⟩
    have heq : C '' ((Ann \ {z | depth 8 z = -1 ∨ depth 8 z = 1}) ×ˢ Ico 0 ε) =
        (c '' (S ×ˢ Ico 0 ε)) \ (c '' (T ×ˢ I)) := by
      apply Subset.antisymm
      · rintro y ⟨z, hz, rfl⟩
        refine ⟨⟨a z, ⟨hfS z.1 hz.1.1, hz.2⟩, rfl⟩, ?_⟩
        rintro ⟨w, hw, he⟩
        have haa := hci (prod_mono hTS subset_rfl hw)
          (haS ⟨hz.1.1, htime hz.2⟩) he
        have aaN5 : w.1 = f z.1 := congrArg Prod.fst haa
        have hfT : f z.1 ∈ T := aaN5 ▸ hw.1
        exact ((sW z.1 hz.1.1).mpr hz.1.2) hfT
      · rintro y ⟨⟨w, hw, rfl⟩, hnot⟩
        have hwT : w.1 ∉ T := fun h =>
          hnot ⟨w, ⟨h, htime hw.2⟩, rfl⟩
        have hwA : w.1 ∈ S \ ((d false \ r false) ∪ (d true \ r true)) :=
          ⟨hw.1, fun h => hwT (h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))⟩
        obtain ⟨z, hz⟩ := H.surjective ⟨w.1, hwA⟩
        have hfz : f z = w.1 := (aeh z).symm.trans (congrArg Subtype.val hz)
        have ahb : ¬ (depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :=
          (sW z z.property).mp (hfz.symm ▸ hwT)
        refine ⟨((z : P2), w.2), ⟨⟨z.property, ahb⟩, hw.2⟩, ?_⟩
        change c (f z, w.2) = c w
        rw [hfz]
    rw [heq, preimage_sdiff]
    exact (hopen ε hε hεδ).sdiff (hbad.preimage continuous_subtype_val)
end PoincareMT.aY
end
section
set_option maxHeartbeats 1400000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aarQ
    {X ι : Type*} [MetricSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R S : Set X}
    (s : oG e S) (hR : IsCompact R) (he : j3 e R)
    (hSR : S ⊆ interior R) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (K L N T P M : SimplicialComplex ℝ (t → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (t → ℝ × V3) → R)
      (W Rpos aZd : Set X)
      (B : N.vertices → OpenPartialHomeomorph X V3)
      (hK : K.faces.Finite) (_hT : T.faces.Finite)
      (hP : P.faces.Finite) (hM : M.faces.Finite) (hN : N.faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype P.faces := hP.fintype
      let : Fintype M.faces := hM.fintype
      let : Fintype N.faces := hN.fintype
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      L ≤ K ∧ T ≤ K ∧ N ≤ T ∧ P ≤ T ∧ M ≤ T ∧ N ≤ P ∧ N ≤ M ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces) ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ P.vertices) → a ∈ P.faces) ∧
      (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ M.vertices) → a ∈ M.faces) ∧
      (∀ Q ∈ ({T, P, M} : Set (SimplicialComplex ℝ (t → ℝ × V3))),
        ∀ a ∈ Q.faces, (∀ v ∈ a, v ∈ N.vertices) → a ∈ N.faces) ∧
      K.space = F '' R ∧ L.space = F '' frontier R ∧ N.space = F '' S ∧
      (∀ x : R, (H x : t → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      IsOpen W ∧ S ⊆ W ∧ Rpos ∪ aZd = W ∧ Rpos ∩ aZd = S ∧
      T.faces = ⋃ p : N.vertices, (K.jZ p).faces ∧
      T.space = ⋃ p : N.vertices, (K.jZ p).space ∧
      MapsTo (fun z => (g z : X)) T.space W ∧
      P.space = T.space ∩ (fun z => (g z : X)) ⁻¹' Rpos ∧
      M.space = T.space ∩ (fun z => (g z : X)) ⁻¹' aZd ∧
      P.space ∪ M.space = T.space ∧ P.space ∩ M.space = N.space ∧
      (∀ a ∈ T.faces, a ∈ P.faces ∨ a ∈ M.faces) ∧
      P.faces ∩ M.faces = N.faces ∧
      (∀ a ∈ N.faces, ∃ b ∈ N.faces, a ⊆ b ∧ b.card = 3) ∧
      (∀ a ∈ N.faces, a.card = 2 → (N.aaQ a).vertices.ncard = 2) ∧
      ∀ p : N.vertices,
        MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
        (B p).source ⊆ W ∧
        (∀ i, (e i).symm.trans (B p) ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B p (g z)) ∧
        InjOn (fun z => B p (g z)) (K.jZ p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (B p).source ∧
          O ⊆ (fun z => (g z : X)) '' (K.jZ p).space) ∧
        B p (g p) ∈ interior ((fun z => B p (g z)) '' (K.jZ p).space) ∧
        (∀ z ∈ (K.jZ p).space,
          (z ∈ N.space ↔ (B p (g z)) 0 = 0) ∧
          ((g z : X) ∈ Rpos ↔ 0 ≤ (B p (g z)) 0) ∧
          ((g z : X) ∈ aZd ↔ (B p (g z)) 0 ≤ 0)) ∧
        T.jZ p = K.jZ p ∧ T.link p = K.link p ∧
        (P.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ (B p (g z)) 0} ∧
        (M.jZ p).space = (K.jZ p).space ∩ {z | (B p (g z)) 0 ≤ 0} ∧
        (N.jZ p).space = (K.jZ p).space ∩ {z | (B p (g z)) 0 = 0} ∧
        (P.link p).space = (K.link p).space ∩ {z | 0 ≤ (B p (g z)) 0} ∧
        (M.link p).space = (K.link p).space ∩ {z | (B p (g z)) 0 ≤ 0} ∧
        (N.link p).space = (K.link p).space ∩ {z | (B p (g z)) 0 = 0} ∧
        c8 V3 (P.jZ p).space
          ((P.link p).space ∪ (N.jZ p).space) ∧
        c8 V3 (M.jZ p).space
          ((M.link p).space ∪ (N.jZ p).space) ∧
        c8 (ℝ × ℝ) (N.jZ p).space (N.link p).space ∧
        Nonempty (SimplicialComplex.cD2 P N p) ∧
        Nonempty (SimplicialComplex.cD2 M N p) := by
  classical
  obtain ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B,
    hFc, hF, hK, hT, hP, hM, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter, ac6⟩ :=
    s.aarS hR he hSR
  have hNK : N ≤ K := fun _ ha => hTK (hNT ha)
  have hPK : P ≤ K := fun _ ha => hTK (hPT ha)
  have hMK : M ≤ K := fun _ ha => hTK (hMT ha)
  have hN : N.faces.Finite := hK.subset hNK
  let : Fintype K.faces := hK.fintype
  let : Fintype P.faces := hP.fintype
  let : Fintype M.faces := hM.fintype
  let : Fintype N.faces := hN.fintype
  have hflat : ∀ p : N.vertices, ∃ f : (t → ℝ × V3) → V3,
      (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
      f p ∈ interior (f '' (K.jZ p).space) ∧
      ∀ z ∈ (K.jZ p).space, z ∈ N.space ↔ f z 0 = 0 := by
    intro p
    obtain ⟨_, _, _, hf, hinj, _, hint, oq, _⟩ := ac6 p
    exact ⟨fun z => B p (g z), hf, hinj, hint, fun z hz => (oq z hz).1⟩
  obtain ⟨hpure, u6⟩ := K.aarW N hK hNK hNf hflat
  refine ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN,
    hFc, hF, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter,
    hpure, u6, ?_⟩
  intro p
  obtain ⟨hsource, hBW, hB, hf, hinj, hO, hint, oq, mEN, iM4,
    dej, dXE, bUJ, ccS, cVc, eBE, aarX, mEO, aj9⟩ := ac6 p
  have hpK : (p : t → ℝ × V3) ∈ K.vertices := hNK p.property
  have aJo : (p : t → ℝ × V3) ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    refine ⟨hpK, ?_⟩
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
    exact hpK
  have hzero : (B p (g p)) 0 = 0 :=
    (oq p aJo).1.mp (N.vertices_subset_space p.property)
  have hpos := K.qOh P N hPK hNP p.property hf hinj
    hzero hint dej (fun z hz => (oq z hz).1)
  let a : V3 ≃L[ℝ] V3 := ContinuousLinearEquiv.neg ℝ
  let f : (t → ℝ × V3) → V3 := fun z => a (B p (g z))
  have hfneg : (K.jZ p).n9 f :=
    hf.postcomp a.toContinuousAffineEquiv.toContinuousAffineMap
  have iM2 : InjOn f (K.jZ p).space := fun _ hx _ hy h =>
    hinj hx hy (a.injective h)
  have mEI : f p 0 = 0 := by
    change -((B p (g p)) 0) = 0
    rw [hzero, neg_zero]
  have e0u : f p ∈ interior (f '' (K.jZ p).space) := by
    change a (B p (g p)) ∈ interior ((a ∘ (fun z => B p (g z))) '' (K.jZ p).space)
    rw [image_comp]
    change a.toHomeomorph (B p (g p)) ∈
      interior (a.toHomeomorph '' ((fun z => B p (g z)) '' (K.jZ p).space))
    rw [← a.toHomeomorph.image_interior]
    exact mem_image_of_mem _ hint
  have iM3 : (M.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ f z 0} := by
    change (M.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ -((B p (g z)) 0)}
    simpa only [neg_nonneg] using dXE
  have mEC (z : t → ℝ × V3) (hz : z ∈ (K.jZ p).space) :
      z ∈ N.space ↔ f z 0 = 0 := by
    change z ∈ N.space ↔ -((B p (g z)) 0) = 0
    simpa only [neg_eq_zero] using (oq z hz).1
  have hneg := K.qOh M N hMK hNM p.property
    hfneg iM2 mEI e0u iM3 mEC
  exact ⟨hsource, hBW, hB, hf, hinj, hO, hint, oq, mEN, iM4,
    dej, dXE, bUJ, ccS, cVc, eBE,
    aarX, mEO, aj9, hpos, hneg⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
theorem mD8 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    IsConnected {x : P2 | ‖x‖ ∈ Ico a 1} := by
  have hprod := (isConnected_sphere (E := P2) (by simp; norm_num) 0 zero_le_one).prod
    (isConnected_Ico ha1)
  have himage : (fun z : P2 × ℝ => z.2 • z.1) ''
      (sphere (0 : P2) 1 ×ˢ Ico a 1) = {x : P2 | ‖x‖ ∈ Ico a 1} := by
    ext x
    constructor
    · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
      have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
      change ‖t • y‖ ∈ Ico a 1
      rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (ha.trans_le ht.1),hy',mul_one]
    · intro hx
      have hnorm : 0 < ‖x‖ := ha.trans_le hx.1
      refine ⟨⟨‖x‖⁻¹ • x,‖x‖⟩,⟨?_,hx⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
          abs_inv,abs_of_pos hnorm,inv_mul_cancel₀ hnorm.ne']
      · simp only [smul_smul,mul_inv_cancel₀ hnorm.ne',one_smul]
  rw [←himage]
  exact hprod.image _ (continuous_snd.smul continuous_fst).continuousOn
theorem qXu
    {E : Type*} [Qb E] {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {f : P2 → E} (hf : Qj f (closedBall (0 : P2) 1))
    (hfi : InjOn f (closedBall (0 : P2) 1)) :
    IsConnected ((f '' {x : P2 | ‖x‖ ∈ Icc a 1}) \ (f '' sphere (0 : P2) 1)) := by
  have heq : ((f '' {x : P2 | ‖x‖ ∈ Icc a 1}) \ (f '' sphere (0 : P2) 1)) =
      f '' {x : P2 | ‖x‖ ∈ Ico a 1} := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hnot⟩
      refine ⟨y,⟨hy.1,lt_of_le_of_ne hy.2 ?_⟩,rfl⟩
      intro heq
      exact hnot ⟨y,mem_sphere_zero_iff_norm.mpr heq,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      refine ⟨⟨y,⟨hy.1,hy.2.le⟩,rfl⟩,?_⟩
      rintro ⟨z,hz,hzy⟩
      have heq : z = y := hfi (sphere_subset_closedBall hz)
        (mem_closedBall_zero_iff.mpr hy.2.le) hzy
      exact (ne_of_lt hy.2) (heq ▸ mem_sphere_zero_iff_norm.mp hz)
  rw [heq]
  exact (mD8 ha ha1).image _
    (hf.mono (fun x hx => mem_closedBall_zero_iff.mpr hx.2.le))
theorem _root_.IsPreconnected.eBI
    {X : Type*} [Qb X] {A R : Set X}
    (hA : IsPreconnected A) (cW : Disjoint A (frontier R))
    (nZ : (A ∩ interior R).Nonempty) : A ⊆ interior R := by
  apply hA.subset_of_closure_inter_subset isOpen_interior nZ
  rintro x ⟨an3,hxA⟩
  by_contra hx
  exact disjoint_left.mp cW hxA
    ⟨closure_mono interior_subset an3,hx⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.qXj
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    {c q : Set E} {p : E → X} (hc : c8 P2 c q)
    (hp : e5 e p c) (hpi : InjOn p c)
    (hcap : (p '' c) ∩ S = p '' q) (lW : s.map '' r = p '' q) :
    ∃ t : ∀ b, oG e ((s.map '' d b) ∪ (p '' c)),
      (∀ b, EqOn (t b).map s.map (d b)) ∧
      (∀ b, (t b).map '' d b.rev = p '' c) ∧
      (s.map '' d 0) ∪ (s.map '' d 1) = S ∧
      (s.map '' d 0) ∩ (s.map '' d 1) = p '' q ∧
      ((s.map '' d 0) ∪ (p '' c)) ∪ ((s.map '' d 1) ∪ (p '' c)) = S ∪ (p '' c) ∧
      ((s.map '' d 0) ∪ (p '' c)) ∩ ((s.map '' d 1) ∪ (p '' c)) = p '' c ∧
      (∀ b, ((s.map '' d b) ∪ (p '' c)) ∩ S = s.map '' d b) ∧
      (∀ b, ((s.map '' d b) ∪ (p '' c)) \ (p '' c) =
        (s.map '' d b) \ (p '' q)) := by
  classical
  have kH (b : Fin 2) : d b ∪ d b.rev = Sphere := by
    fin_cases b
    · simpa using oL
    · simpa [union_comm] using oL
  have aaTq (b : Fin 2) : d b ∩ d b.rev = r := by
    fin_cases b
    · simpa using hinter
    · simpa [inter_comm] using hinter
  choose t ht htb using fun b => s.qXB he
    (hd b) (hd b.rev) hc hp hpi (kH b) (aaTq b) hcap lW
  have hdS (b : Fin 2) : d b ⊆ Sphere := subset_union_left.trans (kH b).subset
  have hsS : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [s.map_eq ⟨x,hx⟩]
      exact (s.parametrization ⟨x,hx⟩).property
    · intro y hy
      obtain ⟨x,hx⟩ := s.parametrization.surjective ⟨y,hy⟩
      exact ⟨x,x.property,(s.map_eq x).trans (congrArg Subtype.val hx)⟩
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have aar : (s.map '' d 0) ∪ (s.map '' d 1) = S := by
    rw [←image_union,oL,hsS]
  have e0J : (s.map '' d 0) ∩ (s.map '' d 1) = p '' q := by
    rw [←lW,←hinter]
    apply Subset.antisymm
    · rintro x ⟨⟨y,hy,hyx⟩,⟨z,hz,hzx⟩⟩
      have hyz := hsi (hdS 0 hy) (hdS 1 hz) (hyx.trans hzx.symm)
      exact ⟨y,⟨hy,hyz.symm ▸ hz⟩,hyx⟩
    · rintro x ⟨y,hy,hyx⟩
      exact ⟨⟨y,hy.1,hyx⟩,⟨y,hy.2,hyx⟩⟩
  have hret (b : Fin 2) : s.map '' d b ⊆ S := (image_mono (hdS b)).trans hsS.subset
  have gPH (b : Fin 2) : p '' q ⊆ s.map '' d b :=
    lW.symm.subset.trans (image_mono (hd b).1)
  refine ⟨t,ht,htb,aar,e0J,?_,?_,?_,?_⟩
  · rw [union_union_union_comm,aar,union_self]
  · apply Subset.antisymm
    · rintro x ⟨hx | hx,hx' | hx'⟩
      · exact image_mono hc.1 (e0J.subset ⟨hx,hx'⟩)
      · exact hx'
      · exact hx
      · exact hx
    · intro x hx
      exact ⟨Or.inr hx,Or.inr hx⟩
  · intro b
    apply Subset.antisymm
    · rintro x ⟨hx | hx,hxS⟩
      · exact hx
      · exact gPH b (hcap.subset ⟨hx,hxS⟩)
    · intro x hx
      exact ⟨Or.inl hx,hret b hx⟩
  · intro b
    ext x
    constructor
    · rintro ⟨hx | hx,hn⟩
      · exact ⟨hx,fun hq => hn (image_mono hc.1 hq)⟩
      · exact False.elim (hn hx)
    · rintro ⟨hx,hn⟩
      exact ⟨Or.inl hx,fun hc => hn (hcap.subset ⟨hc,hret b hx⟩)⟩
theorem oG.aaRp
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {c q : Set E} {p : E → X} (hc : c8 P2 c q)
    (hp : e5 e p c) (hpi : InjOn p c)
    (hcap : (p '' c) ∩ S = p '' q)
    (z : S) (hz : (z : X) ∉ p '' q) :
    ∃ (m : ℕ) (R : Polygon V3 (m + 3)) (d : Fin 2 → Set V3),
      Function.Injective R ∧ R.vH ∧
      (∀ b, c8 P2 (d b) (R.boundary ℝ)) ∧
      d 0 ∪ d 1 = Sphere ∧ d 0 ∩ d 1 = R.boundary ℝ ∧
      s.map '' R.boundary ℝ = p '' q ∧
      ∃ t : ∀ b, oG e ((s.map '' d b) ∪ (p '' c)),
        (∀ b, EqOn (t b).map s.map (d b)) ∧
        (∀ b, (t b).map '' d b.rev = p '' c) ∧
        (s.map '' d 0) ∪ (s.map '' d 1) = S ∧
        (s.map '' d 0) ∩ (s.map '' d 1) = p '' q ∧
        ((s.map '' d 0) ∪ (p '' c)) ∪ ((s.map '' d 1) ∪ (p '' c)) = S ∪ (p '' c) ∧
        ((s.map '' d 0) ∪ (p '' c)) ∩ ((s.map '' d 1) ∪ (p '' c)) = p '' c ∧
        (∀ b, ((s.map '' d b) ∪ (p '' c)) ∩ S = s.map '' d b) ∧
        (∀ b, ((s.map '' d b) ∪ (p '' c)) \ (p '' c) =
          (s.map '' d b) \ (p '' q)) := by
  obtain ⟨n,P,hPi,hP,hPq⟩ := hc.bIv
  let J := P.aSn hP
  have hJ := P.bew hP
  have hJs : J.space = q := (P.a69 hP).trans hPq
  have hpq : e5 e p (P.boundary ℝ) := by
    rw [←P.a69 hP]
    exact hp.restrict_finite J hJ (hJs.subset.trans hc.1)
  have hqS : p '' q ⊆ S := hcap.symm.subset.trans inter_subset_right
  obtain ⟨m,R,d,hRi,hR,hd,oL,hinter,lW⟩ :=
    s.mLZ he P hP hPi hpq
      (hpi.mono (hPq.subset.trans hc.1))
      (by simpa only [hPq] using hqS) z (by simpa only [hPq] using hz)
  have b3k : s.map '' R.boundary ℝ = p '' q := by simpa only [hPq] using lW
  exact ⟨m,R,d,hRi,hR,hd,oL,hinter,b3k,
    s.qXj he d hd oL hinter hc hp hpi hcap b3k⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def a4X : T ≃ₜ Qd p :=
  (aHc (Fin 1)).trans
    (Homeomorph.funUnique (Fin 1) (Qd p))
theorem m9u (t : ℝ) :
    a4X (QuotientAddGroup.mk (fun _ : Fin 1 => t)) =
      (t : Qd p) := rfl
theorem ab9g (t : ℝ) :
    a4X.symm (t : Qd p) =
      QuotientAddGroup.mk (fun _ : Fin 1 => t) := by
  apply a4X.injective
  rw [a4X.apply_symm_apply,
    m9u]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V3) 1
local notation "J" => Icc (0 : ℝ) (1 / 8)
local notation "I" => Icc (0 : ℝ) 1
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
variable {E X ι : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qa X V3}
theorem kc4
    (L : SimplicialComplex ℝ E) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (qH : Q ≃ₜ L.space) (hqH : qH.f8)
    (h : (Q ×ˢ J : Set (V3 × ℝ)) ≃ₜ T) (hh : h.f8)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ f : V3 → X, e5 e f T ∧ InjOn f T ∧
      f '' T = c '' (L.space ×ˢ Icc 0 ε) ∧
      ∀ z : (Q ×ˢ J : Set (V3 × ℝ)),
        f (h z) = c ((qH ⟨(z : V3 × ℝ).1, z.property.1⟩ : E),
          8 * ε * (z : V3 × ℝ).2) := by
  obtain ⟨q, hq, abR⟩ := hqH
  obtain ⟨g, hg, ag6⟩ := hh.symm
  have hgm : MapsTo g T (Q ×ˢ J) := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩]
    exact (h.symm ⟨x, hx⟩).property
  have hginj : InjOn g T := by
    intro x hx y hy hxy
    rw [← ag6 ⟨x, hx⟩, ← ag6 ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (h.symm.injective (Subtype.ext hxy))
  have hgh (z : (Q ×ˢ J : Set (V3 × ℝ))) : g (h z) = (z : V3 × ℝ) := by
    rw [← ag6 (h z), h.symm_apply_apply]
  have jg : 0 < 8 * ε := by positivity
  let A : ℝ →ᴬ[ℝ] ℝ := ((8 * ε) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨M, hM, hMJ, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 / 8 by norm_num)
  have hA : fF (fun t : ℝ => 8 * ε * t) J :=
    ⟨M, hM, hMJ, M.wY A⟩
  let ψ : V3 × ℝ → E × ℝ := Prod.map q (fun t => 8 * ε * t)
  have hψ : fF ψ (Q ×ˢ J) := hq.prodMap hA
  have hψm : MapsTo ψ (Q ×ˢ J) (L.space ×ˢ Icc 0 ε) := by
    intro z hz
    have hbase : q z.1 ∈ L.space := by
      rw [← abR ⟨z.1, hz.1⟩]
      exact (qH ⟨z.1, hz.1⟩).property
    refine ⟨hbase, mul_nonneg jg.le hz.2.1, ?_⟩
    change 8 * ε * z.2 ≤ ε
    nlinarith [hz.2.2]
  have hsub : L.space ×ˢ Icc (0 : ℝ) ε ⊆ L.space ×ˢ I :=
    fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans hε1⟩
  have g8L : InjOn ψ (Q ×ˢ J) := by
    intro z hz w hw hzw
    have fO : q z.1 = q w.1 := congrArg (fun v : E × ℝ => v.1) hzw
    rw [← abR ⟨z.1, hz.1⟩, ← abR ⟨w.1, hw.1⟩] at fO
    have hfst : z.1 = w.1 := congrArg Subtype.val (qH.injective (Subtype.ext fO))
    have htime : 8 * ε * z.2 = 8 * ε * w.2 :=
      congrArg (fun v : E × ℝ => v.2) hzw
    exact Prod.ext hfst (mul_left_cancel₀ jg.ne' htime)
  have erA : InjOn c (L.space ×ˢ I) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw)
  let f : V3 → X := c ∘ ψ ∘ g
  have hψg : fF (ψ ∘ g) T := hψ.comp hg hgm
  obtain ⟨K, hK, hKT, _⟩ := hg
  have hf : e5 e f T := by
    have hPL := hc.afH K hK (hKT.symm ▸ hψg)
      (fun _ hx => hsub (hψm (hgm (hKT.subset hx))))
    exact hKT ▸ hPL
  have hfi : InjOn f T := by
    intro x hx y hy hxy
    apply hginj hx hy
    apply g8L (hgm hx) (hgm hy)
    exact erA (hsub (hψm (hgm hx))) (hsub (hψm (hgm hy))) hxy
  have hvalue (z : (Q ×ˢ J : Set (V3 × ℝ))) :
      f (h z) = c ((qH ⟨(z : V3 × ℝ).1, z.property.1⟩ : E),
        8 * ε * (z : V3 × ℝ).2) := by
    change c (ψ (g (h z))) = _
    rw [hgh]
    change c (q (z : V3 × ℝ).1, 8 * ε * (z : V3 × ℝ).2) = _
    rw [← abR ⟨(z : V3 × ℝ).1, z.property.1⟩]
  refine ⟨f, hf, hfi, ?_, hvalue⟩
  apply Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨ψ (g z), hψm (hgm hz), rfl⟩
  · rintro x ⟨w, hw, rfl⟩
    let z0 : Q := qH.symm ⟨w.1, hw.1⟩
    have ht : w.2 / (8 * ε) ∈ J := by
      refine ⟨div_nonneg hw.2.1 jg.le, (div_le_iff₀ jg).mpr ?_⟩
      nlinarith [hw.2.2]
    let z : (Q ×ˢ J : Set (V3 × ℝ)) := ⟨((z0 : V3), w.2 / (8 * ε)), z0.property, ht⟩
    refine ⟨h z, (h z).property, ?_⟩
    rw [hvalue]
    change c ((qH (qH.symm ⟨w.1, hw.1⟩) : E), 8 * ε * (w.2 / (8 * ε))) = c w
    rw [qH.apply_symm_apply]
    have htime : 8 * ε * (w.2 / (8 * ε)) = w.2 := by
      field_simp [hε.ne']
    rw [htime]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
open Classical in
structure cc0 {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (R : Set X) where
  vertices : Finset R
  coordinates : X → (vertices → ℝ × V3)
  complex : SimplicialComplex ℝ (vertices → ℝ × V3)
  boundary : SimplicialComplex ℝ (vertices → ℝ × V3)
  homeomorph : R ≃ₜ complex.space
  inverse : (vertices → ℝ × V3) → R
  i0v : Qf coordinates
  c4K : ∀ i,
    k7 (coordinates ∘ (e i).symm) (e i).target
  finite : complex.faces.Finite
  boundary_le : boundary ≤ complex
  eaP : ∀ x : R, (homeomorph x : vertices → ℝ × V3) = coordinates x
  inverse_eq : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  iOD : e5 e (fun z => (inverse z : X)) complex.space
  aBy : ∀ z ∈ complex.space, (inverse z : X) ∈ frontier R ↔ z ∈ boundary.space
  eCj : Finset R
  aeM : SimplicialComplex ℝ (eCj → ℝ × V3)
  eCi : aeM.space ≃ₜ boundary.space
  collar : (eCj → ℝ × V3) × ℝ → (vertices → ℝ × V3)
  mJX : aeM.faces.Finite
  iOZ : fF collar (aeM.space ×ˢ I)
  dck : InjOn collar (aeM.space ×ˢ I)
  d8f : MapsTo collar (aeM.space ×ˢ I) complex.space
  cUP : ∀ z : aeM.space,
    collar ((z : eCj → ℝ × V3), 0) = eCi z
  ab2m : ∀ z ∈ aeM.space ×ˢ I, collar z ∈ boundary.space ↔ z.2 = 0
  bMk : IsOpen ((Subtype.val : complex.space → (vertices → ℝ × V3)) ⁻¹'
    (collar '' (aeM.space ×ˢ Ico (0 : ℝ) 1)))
namespace cc0
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X}
theorem cwB (M : cc0 e R) :
    InjOn M.coordinates R := by
  intro x hx y hy hxy
  exact congrArg Subtype.val (M.homeomorph.injective (Subtype.ext
    ((M.eaP ⟨x, hx⟩).trans (hxy.trans (M.eaP ⟨y, hy⟩).symm))))
theorem gSb (M : cc0 e R) :
    MapsTo M.coordinates R M.complex.space := by
  intro x hx
  rw [← M.eaP ⟨x, hx⟩]
  exact (M.homeomorph ⟨x, hx⟩).property
theorem iOE (M : cc0 e R) (x : X) (hx : x ∈ R) :
    (M.inverse (M.coordinates x) : X) = x := by
  rw [← M.eaP ⟨x, hx⟩, M.inverse_eq, M.homeomorph.symm_apply_apply]
theorem m8s (M : cc0 e R) (x : X) (hx : x ∈ R) :
    M.coordinates x ∈ M.boundary.space ↔ x ∈ frontier R := by
  rw [← M.aBy _ (M.gSb hx), M.iOE x hx]
end cc0
theorem j3.keu
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (hR : Qg R) (dg8 : R.Nonempty) :
    Nonempty (cc0 e R) := by
  classical
  obtain ⟨s, phi, K, A, H, g, HA, jw, aDI, hK, hAK, _, _, hKs,
    hAs, hH, _, hg, abw, _, ab92, fq, _⟩ :=
    he.eiY hR dg8
  have bfy : InjOn phi R := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))))
  have hmem (x : X) (hx : x ∈ R) : phi x ∈ A.space ↔ x ∈ frontier R := by
    rw [hAs]
    constructor
    · rintro ⟨y, hy, heq⟩
      exact bfy (he.closed.frontier_subset hy) hx heq ▸ hy
    · intro h
      exact mem_image_of_mem phi h
  have hne : (interior R).Nonempty := closure_nonempty_iff.mp
    (he.aJn.symm ▸ dg8)
  obtain ⟨t, L, HB, c, hL, hc, hi, lU, hbase, kZ,
    delta, hdelta, aZL, _, hopen⟩ :=
    he.i1n hR hne isOpen_univ (subset_univ _)
  let E := t → ℝ × V3
  let F := s → ℝ × V3
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨T, hT, hTs, _⟩ := L.bwJ J hL hJ
  rw [hJs] at hTs
  have cFg : fF (phi ∘ c) (L.space ×ˢ I) := by
    have h := (hTs.symm ▸ hc).aQN T hT aDI
    exact hTs ▸ h
  let a : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (delta • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have aFg : MapsTo a (L.space ×ˢ I) (L.space ×ˢ I) := by
    intro z hz
    exact ⟨hz.1, mul_nonneg hdelta.le hz.2.1, by
      change delta * z.2 ≤ 1
      nlinarith [hz.2.2]⟩
  have a3w : fF a (L.space ×ˢ I) :=
    hTs ▸ (T.wY a).afb hT
  let d : E × ℝ → F := (phi ∘ c) ∘ a
  have dXx : fF d (L.space ×ˢ I) := cFg.comp a3w aFg
  have aSG (z : E × ℝ) : d z = phi (c (z.1, delta * z.2)) := rfl
  have hMZ : InjOn d (L.space ×ˢ I) := by
    intro z hz w hw hzw
    have cZv := bfy (lU (aFg hz)) (lU (aFg hw)) hzw
    have fnf := congrArg Subtype.val (hi.injective
      (a₁ := ⟨a z, aFg hz⟩) (a₂ := ⟨a w, aFg hw⟩) cZv)
    have hfst := congrArg Prod.fst fnf
    have hsnd := congrArg Prod.snd fnf
    exact Prod.ext hfst (mul_left_cancel₀ hdelta.ne' hsnd)
  have c0t : MapsTo d (L.space ×ˢ I) K.space := by
    intro z hz
    rw [hKs]
    exact mem_image_of_mem phi (lU (aFg hz))
  let HB' : L.space ≃ₜ A.space := HB.trans HA.symm
  have hzero (z : L.space) : d ((z : E), 0) = HB' z := by
    rw [aSG, mul_zero, hbase]
    exact ((ab92 (HB z)).trans (hH _)).symm
  have ab93 (z : E × ℝ) (hz : z ∈ L.space ×ˢ I) :
      d z ∈ A.space ↔ z.2 = 0 := by
    change phi (c (a z)) ∈ A.space ↔ _
    rw [hmem _ (lU (aFg hz))]
    have h := kZ ⟨a z, aFg hz⟩
    change c (a z) ∈ frontier R ↔ delta * z.2 = 0 at h
    exact h.trans (mul_eq_zero.trans (or_iff_right hdelta.ne'))
  have iSo : d '' (L.space ×ˢ Ico (0 : ℝ) 1) =
      phi '' (c '' (L.space ×ˢ Ico (0 : ℝ) delta)) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨c (a z), ⟨a z, ⟨hz.1, mul_nonneg hdelta.le hz.2.1, ?_⟩, rfl⟩, rfl⟩
      change delta * z.2 < delta
      nlinarith [hz.2.2]
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(z.1, z.2 / delta),
        ⟨hz.1, div_nonneg hz.2.1 hdelta.le, (div_lt_one hdelta).mpr hz.2.2⟩, ?_⟩
      rw [aSG]
      congr 2
      apply Prod.ext
      · rfl
      · dsimp
        field_simp
  have c4q : c '' (L.space ×ˢ Ico (0 : ℝ) delta) ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact lU ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have mS2 : IsOpen ((Subtype.val : K.space → F) ⁻¹'
      (d '' (L.space ×ˢ Ico (0 : ℝ) 1))) := by
    have heq : (Subtype.val : K.space → F) ⁻¹'
        (d '' (L.space ×ˢ Ico (0 : ℝ) 1)) =
        H.symm ⁻¹' ((Subtype.val : R → X) ⁻¹'
          (c '' (L.space ×ˢ Ico (0 : ℝ) delta))) := by
      ext z
      rw [iSo]
      change (z : F) ∈ phi '' (c '' (L.space ×ˢ Ico (0 : ℝ) delta)) ↔
        (H.symm z : X) ∈ c '' (L.space ×ˢ Ico (0 : ℝ) delta)
      constructor
      · rintro ⟨x, hx, hxz⟩
        have hh : H ⟨x, c4q hx⟩ = z := Subtype.ext ((hH _).trans hxz)
        have hpoint : (H.symm z : X) = x := by rw [← hh, H.symm_apply_apply]
        exact hpoint.symm ▸ hx
      · intro hx
        exact ⟨H.symm z, hx, (hH _).symm.trans (congrArg Subtype.val (H.apply_symm_apply z))⟩
    rw [heq]
    exact (hopen delta hdelta le_rfl).preimage H.symm.continuous
  exact ⟨⟨s, phi, K, A, H, g, jw, aDI, hK, hAK, hH, hg, abw,
    fq, t, L, HB', d, hL, dXx, hMZ, c0t, hzero, ab93, mS2⟩⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "V1" => (Fin 1 → ℝ)
local notation "D0" => closedBall (0 : V0) 1
local notation "D1" => closedBall (0 : V1) 1
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "H1" => abh (Fin 1) (Fin 2) L1
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "C1" => AddCircle (4 * (128 : ℝ))
noncomputable def ahg : H0 ≃ₜ ((C0 × C0) × C0) where
  toFun z := e4s z.2
  invFun z := (⟨0, mem_closedBall_self zero_le_one⟩,
    e4s.symm z)
  left_inv z := Prod.ext (Subsingleton.elim _ _)
    (e4s.symm_apply_apply z.2)
  right_inv z := e4s.apply_symm_apply z
  continuous_toFun := e4s.continuous.comp continuous_snd
  continuous_invFun := continuous_const.prodMk e4s.symm.continuous
theorem acas :
    agD (Fin 0) (Fin 3) L0 = ∅ := by
  ext z
  change (‖(z.1 : V0)‖ = 1 ∧ True) ↔ False
  have hz : (z.1 : V0) = 0 := Subsingleton.elim _ _
  rw [hz, norm_zero]
  norm_num
noncomputable def aKy : H1 ≃ₜ ((D1 × C1) × C1) := by
  let q := aHc (Fin 2)
  refine {
    toFun := fun z => ((z.1, q z.2 0), q z.2 1)
    invFun := fun z => (z.1.1, q.symm ![z.1.2, z.2])
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_
  }
  · intro z
    change (z.1, q.symm ![q z.2 0, q z.2 1]) = z
    apply Prod.ext
    · rfl
    · apply q.injective
      rw [q.apply_symm_apply]
      funext i
      fin_cases i <;> rfl
  · intro z
    change ((z.1.1, q (q.symm ![z.1.2, z.2]) 0),
      q (q.symm ![z.1.2, z.2]) 1) = z
    rw [q.apply_symm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (continuous_fst.prodMk
      ((continuous_apply 0).comp (q.continuous.comp continuous_snd))).prodMk
        ((continuous_apply 1).comp (q.continuous.comp continuous_snd))
  · apply continuous_fst.fst.prodMk
    apply q.symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.snd
    · exact continuous_snd
theorem m7P (x : D1) (s t : ℝ) :
    aKy (x, QuotientAddGroup.mk ![s, t]) =
      ((x, (s : C1)), (t : C1)) := rfl
theorem ror (x : D1) (s t : ℝ) :
    aKy.symm ((x, (s : C1)), (t : C1)) =
      (x, QuotientAddGroup.mk ![s, t]) := by
  apply aKy.injective
  rw [aKy.apply_symm_apply,
    m7P]
def dJY : Set (D1 × C1) :=
  {z | ‖(z.1 : V1)‖ = 1}
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem ab1I
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qg R) (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (G : D → Qa X C3)
    (c9N : ∀ z : D, j z ∈ (G z).source)
    (dXR : ∀ z i, k7
      ((e i).symm.trans (G z)) ((e i).symm.trans (G z)).source) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 4 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C) (u : (s → ℝ × V3) → V2),
      Qg C ∧ R ⊆ interior C ∧ Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' C ∧ (A 0).space = F '' R ∧
      (A 1).space = F '' frontier R ∧ (A 2).space = F '' (j '' D) ∧
      (A 3).space = F '' (j '' Q) ∧
      (A 2).space ∩ (A 1).space = (A 3).space ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Qj g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      K.n9 u ∧ (∀ z : D, u (F (j z)) = (z : V2)) ∧
      (∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) ∧
      ∀ p ∈ (A 2).vertices, ∃ z : D,
        MapsTo (fun w => (g w : X)) (K.jZ p).space (G z).source ∧
        (K.jZ p).n9 (fun w => G z (g w)) ∧
        InjOn (fun w => G z (g w)) (K.jZ p).space ∧
        (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ (G z).source ∧
          O ⊆ (fun w => (g w : X)) '' (K.jZ p).space) ∧
        G z (g p) ∈ interior ((fun w => G z (g w)) '' (K.jZ p).space) := by
  classical
  obtain ⟨s, F, C, K0, A0, H0, g, u, hC, gX9, hFc, hF, hK0, hA0,
    aGr, eI2, m1V, iXu, m1W, ab1N, hH0, hgc, hg, abw, kRF, hu, r8⟩ :=
    ab1O hR he hj hemb hDR kZ
  have hDC : MapsTo j D C := fun _ hz => interior_subset (gX9 (hDR hz))
  have apA (x : (A0 2).space) :
      u x ∈ D ∧ j (u x) = (g x : X) :=
    rqo H0 F g hH0 hg hDC u hu (iXu.subset x.property)
  let z : (A0 2).space → D := fun x => ⟨u x, (apA x).1⟩
  let B (x : (A0 2).space) := G (z x)
  have eIx (x : (A0 2).space) : (g x : X) ∈ (B x).source := by
    rw [← (apA x).2]
    exact c9N (z x)
  obtain ⟨K, A, hK, asp, hA, ac6⟩ :=
    abw.mEB K0 hK0
      ((A0 2).adC (hA0 2).2.1)
      (SimplicialComplex.zV (hA0 2).1)
      B (fun x i => dXR (z x) i) eIx
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
      A0 (fun a => (hA0 a).2.1)
      (fun a => SimplicialComplex.zV (hA0 a).1)
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  have hHF (x : C) : (H x : s → ℝ × V3) = F x := hH0 x
  have hg' (x : K.space) : (g x : X) = (H.symm x : X) :=
    hg ⟨x, asp.aaN.subset x.property⟩
  have hA2 : (A 2).space = F '' (j '' D) := (hA 2).2.1.trans iXu
  have hAint : (A 2).space ∩ (A 1).space = (A 3).space := by
    rw [(hA 2).2.1, (hA 1).2.1, (hA 3).2.1]
    exact ab1N
  refine ⟨s, F, C, K, A, H, g, u, hC, gX9, hFc, hF, hK, ?_,
    asp.aaN.trans aGr, (hA 0).2.1.trans eI2, (hA 1).2.1.trans m1V,
    hA2, (hA 3).2.1.trans m1W, hAint, hHF,
    asp.aaN.symm ▸ hgc, hg', asp.aaN.symm ▸ abw,
    asp.a50 kRF, hu, r8, ?_⟩
  · exact fun a => ⟨(hA a).1, hK.subset (hA a).1, (hA a).2.2⟩
  · intro p hp
    have hpK : p ∈ K.vertices := (hA 2).1 hp
    have cpD : p ∈ (A0 2).space :=
      (hA 2).2.1.subset ((A 2).vertices_subset_space hp)
    obtain ⟨x, _, hsource, n8⟩ := ac6 p hpK cpD
    have hpR : (g p : X) ∈ R := by
      obtain ⟨hpD, anH⟩ := apA ⟨p, cpD⟩
      rw [← anH]
      exact hDR hpD
    obtain ⟨hinj, hO, hint⟩ :=
      K.dgd hK H g hg'
        hpK (gX9 hpR) (G (z x)) hsource
    exact ⟨z x, hsource, n8, hinj, hO, hint⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "p" => (4 * (128 : ℝ))
theorem aark
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (x : abh ι κ L) :
    ∃ (s : C(Qd p, abh ι κ L))
      (r : C(abh ι κ L, Qd p)),
      s 0 = x ∧ Function.LeftInverse r s := by
  classical
  obtain ⟨_, _, q, _⟩ := rqb (Equiv.refl κ)
    L (afI κ)
  let t := q.trans (aHc κ)
  let k : κ := Classical.choice inferInstance
  let v : Qd p → κ → Qd p :=
    fun z i => if i = k then z + t x.2 k else t x.2 i
  have hv : Qf v := by
    apply continuous_pi
    intro i
    by_cases hi : i = k
    · simp only [v, hi, if_pos rfl]
      exact continuous_id.add continuous_const
    · simpa only [v, if_neg hi] using
        (continuous_const : Qf (fun _ : Qd p => t x.2 i))
  let s : C(Qd p, abh ι κ L) :=
    ⟨fun z => (x.1, t.symm (v z)), continuous_const.prodMk (t.symm.continuous.comp hv)⟩
  let r : C(abh ι κ L, Qd p) :=
    ⟨fun y => t y.2 k - t x.2 k,
      ((continuous_apply k).comp (t.continuous.comp continuous_snd)).sub continuous_const⟩
  refine ⟨s, r, ?_, ?_⟩
  · apply Prod.ext
    · rfl
    change t.symm (v 0) = x.2
    apply t.injective
    rw [t.apply_symm_apply]
    funext i
    by_cases hi : i = k <;> simp [v, hi]
  · intro z
    change t (t.symm (v z)) k - t x.2 k = z
    rw [t.apply_symm_apply]
    simp only [v, if_pos rfl, add_sub_cancel_right]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X : Type*} [Qb X] {p : ℝ} [Fact (0 < p)]
theorem ab8I
    (q : C(X, Qd p)) {R : Set X} {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (R ∩ q ⁻¹' AddCircle.nV p a b) =
      ((R ∩ q ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ q ⁻¹' {(a : Qd p)}) ∪ (R ∩ q ⁻¹' {(b : Qd p)})))
    {x : X} (hx : x ∈ interior R) :
    x ∈ interior (R ∩ q ⁻¹' AddCircle.nV p a b) ↔
      q x ∈ interior (AddCircle.nV p a b) := by
  have hxR : x ∈ R := interior_subset hx
  have hxB : x ∉ frontier R := fun h => disjoint_left.mp disjoint_interior_frontier hx h
  have hmem : x ∈ R ∩ q ⁻¹' AddCircle.nV p a b ↔
      q x ∈ AddCircle.nV p a b := and_iff_right hxR
  have hf : x ∈ frontier (R ∩ q ⁻¹' AddCircle.nV p a b) ↔
      q x ∈ frontier (AddCircle.nV p a b) := by
    rw [cW, AddCircle.d0i p ha hab.le hb]
    simp only [mem_union, mem_inter_iff, hxB, and_false, false_or, mem_preimage,
      hxR, true_and, mem_singleton_iff, mem_insert_iff]
  rw [← self_sdiff_frontier (R ∩ q ⁻¹' AddCircle.nV p a b),
    ← self_sdiff_frontier (AddCircle.nV p a b)]
  exact and_congr hmem (not_congr hf)
theorem kpU
    (q : C(X, Qd p)) {R : Set X} {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (R ∩ q ⁻¹' AddCircle.nV p a b) =
      ((R ∩ q ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ q ⁻¹' {(a : Qd p)}) ∪ (R ∩ q ⁻¹' {(b : Qd p)}))) :
    ∀ x ∈ interior R,
      x ∈ R ∩ q ⁻¹' AddCircle.nV p b (a + p) ↔
        x ∈ (interior (R ∩ q ⁻¹' AddCircle.nV p a b))ᶜ := by
  intro x hx
  rw [← acr.gX0 p ha hab hb]
  change (x ∈ R ∧ q x ∉ interior (AddCircle.nV p a b)) ↔ _
  rw [and_iff_right (interior_subset hx)]
  exact (not_congr (ab8I q ha hab hb cW hx)).symm
theorem kqb
    {ι : Type*} {e : ι → Qa X V3}
    (q : C(X, Qd p)) {R : Set X} (hR : IsClosed R) {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p)
    (he : j3 e (R ∩ q ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ q ⁻¹' AddCircle.nV p a b) =
      ((R ∩ q ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ q ⁻¹' {(a : Qd p)}) ∪ (R ∩ q ⁻¹' {(b : Qd p)}))) :
    frontier (R ∩ q ⁻¹' AddCircle.nV p b (a + p)) =
      ((R ∩ q ⁻¹' AddCircle.nV p b (a + p)) ∩ frontier R) ∪
        ((R ∩ q ⁻¹' {(a : Qd p)}) ∪ (R ∩ q ⁻¹' {(b : Qd p)})) := by
  let N := R ∩ q ⁻¹' AddCircle.nV p a b
  let C := R ∩ q ⁻¹' AddCircle.nV p b (a + p)
  have hclosed : IsClosed C := hR.inter
    ((AddCircle.br5 p b (a + p)).isClosed.preimage q.continuous)
  have hlocal (x : X) (hx : x ∈ interior R) : x ∈ frontier C ↔ x ∈ frontier N := by
    have h := acr.kpo isOpen_interior
      (kpU q ha hab hb cW) hx
    rwa [he.cLC] at h
  have hold (x : X) (hx : x ∈ C) (hxI : x ∉ interior R) : x ∈ frontier C := by
    apply (mem_frontier_iff_notMem_interior hx).mpr
    exact fun h => hxI (interior_mono inter_subset_left h)
  have rP : (R ∩ q ⁻¹' {(a : Qd p)}) ∪
      (R ∩ q ⁻¹' {(b : Qd p)}) ⊆ C := by
    intro x hx
    rcases hx with hx | hx
    · refine ⟨hx.1, ?_⟩
      change q x ∈ AddCircle.nV p b (a + p)
      rw [show q x = (a : AddCircle p) from hx.2]
      exact ⟨a + p, ⟨by linarith, le_rfl⟩, AddCircle.coe_add_period p a⟩
    · refine ⟨hx.1, ?_⟩
      change q x ∈ AddCircle.nV p b (a + p)
      rw [show q x = (b : AddCircle p) from hx.2]
      exact ⟨b, ⟨le_rfl, by linarith⟩, rfl⟩
  apply Subset.antisymm
  · intro x hx
    by_cases hxI : x ∈ interior R
    · have hf := (hlocal x hxI).mp hx
      rw [cW] at hf
      rcases hf with hf | hf
      · exact (disjoint_left.mp disjoint_interior_frontier hxI hf.2).elim
      · exact Or.inr hf
    · have hxC := hclosed.frontier_subset hx
      exact Or.inl ⟨hxC, (mem_frontier_iff_notMem_interior hxC.1).mpr hxI⟩
  · intro x hx
    rcases hx with hx | hx
    · exact hold x hx.1 (fun h => disjoint_left.mp disjoint_interior_frontier h hx.2)
    · by_cases hxI : x ∈ interior R
      · exact (hlocal x hxI).mpr (cW.symm.subset (Or.inr hx))
      · exact hold x (rP hx) hxI
theorem rsg
    {ι : Type*} {e : ι → Qa X V3}
    (q0 q1 : C(X, Qd p)) {R : Set X} (hR : IsClosed R) {c a b : ℝ}
    (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hold : j3 e (R ∩ q0 ⁻¹' AddCircle.nV p b (a + p)))
    (hnew : j3 e (R ∩ q1 ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ q1 ⁻¹' AddCircle.nV p a b) =
      ((R ∩ q1 ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ q1 ⁻¹' {(a : Qd p)}) ∪ (R ∩ q1 ⁻¹' {(b : Qd p)})))
    {A : Set X} (hA : IsClosed A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q1 x = q0 x) :
    j3 e (R ∩ q1 ⁻¹' AddCircle.nV p b (a + p)) := by
  have hclosed : IsClosed (R ∩ q1 ⁻¹' AddCircle.nV p b (a + p)) :=
    hR.inter ((AddCircle.br5 p b (a + p)).isClosed.preimage q1.continuous)
  apply acr.rpo hnew.dHL hold hclosed
    isOpen_interior hA.isOpen_compl
  · intro x _
    by_cases hx : x ∈ interior R
    · exact Or.inl hx
    · exact Or.inr (fun h => hx (hAR h))
  · exact kpU q1 ha hab hb cW
  · intro x hx
    change (x ∈ R ∧ q1 x ∈ AddCircle.nV p b (a + p)) ↔
      (x ∈ R ∧ q0 x ∈ AddCircle.nV p b (a + p))
    rw [nT x hx]
end PoincareMT.aY
end
section
open Set Filter
open scoped Topology
namespace AddMonoidHom
theorem ro0
    {E X : Type*} [Qc E] [Qe ℝ E]
    [AddCommGroup X] [Qb X]
    (p : E →+ X) (hp : IsLocalHomeomorph p) (hsurj : Function.Surjective p)
    (L : E ≃L[ℝ] Qh ℝ (Fin 3)) :
    Nonempty (Poincare.Topology.cMY X) := by
  classical
  let V := Qh ℝ (Fin 3)
  obtain ⟨c, hcover, _, hinv⟩ :=
    p.rkK hp hsurj L.toContinuousAffineEquiv
  change ∀ i y, (c i).symm y = p (L.symm y) at hinv
  have mo (i j : E) (x : X) (hi : x ∈ (c i).source)
      (hj : x ∈ (c j).source) :
      0 < (fderiv ℝ (fun y => c j ((c i).symm y)) (c i x)).toLinearMap.det := by
    let delta := L.symm (c j x) - L.symm (c i x)
    have hquot (k : E) (hk : x ∈ (c k).source) : p (L.symm (c k x)) = x := by
      rw [← hinv k (c k x)]
      exact (c k).left_inv hk
    have hdelta : p delta = 0 := by
      change p (L.symm (c j x) - L.symm (c i x)) = 0
      rw [map_sub, hquot j hj, hquot i hi, sub_self]
    let a : V → V := fun y => L delta + y
    have ha (y : V) : L.symm (a y) = delta + L.symm y := by
      simp only [a, map_add, L.symm_apply_apply]
    have hax : a (c i x) = c j x := by
      simp only [a, delta, map_sub, L.apply_symm_apply, sub_add_cancel]
    have aap (y : V) : (c j).symm (a y) = (c i).symm y := by
      rw [hinv, hinv, ha, map_add, hdelta, zero_add]
    have hlocal : (fun y => c j ((c i).symm y)) =ᶠ[𝓝 (c i x)] a := by
      have hopen : IsOpen (a ⁻¹' (c j).target) :=
        (c j).open_target.preimage (continuous_const.add continuous_id)
      have hx : c i x ∈ a ⁻¹' (c j).target := by
        change a (c i x) ∈ (c j).target
        rw [hax]
        exact (c j).mapsTo hj
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [← aap y]
      exact (c j).right_inv hy
    have hd : HasFDerivAt (fun y => c j ((c i).symm y))
        (ContinuousLinearMap.id ℝ V) (c i x) :=
      ((hasFDerivAt_id (c i x)).const_add (L delta)).congr_of_eventuallyEq hlocal
    rw [hd.fderiv]
    change 0 < (LinearMap.id : V →ₗ[ℝ] V).det
    rw [LinearMap.det_id]
    norm_num
  let choose : X → E := fun x => (hcover x).choose
  refine ⟨{
    charts := {
      atlas := Set.range c
      chartAt := fun x => c (choose x)
      mem_chart_source := fun x => (hcover x).choose_spec
      chart_mem_atlas := fun x => ⟨choose x, rfl⟩ }
    m8Z := ?_ }⟩
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩ x ⟨hi, hj⟩
  exact mo i j x hi hj
end AddMonoidHom
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
theorem abYj :
    Nonempty (Poincare.Topology.cMY X) := by
  let E := (Fin 1 → ℝ) × (Fin 2 → ℝ)
  let lattice := afI (Fin 2)
  let : DiscreteTopology lattice.toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (afI (Fin 2)))
  let p : E →+ X :=
    (AddMonoidHom.id (Fin 1 → ℝ)).prodMap (QuotientAddGroup.mk' lattice.toAddSubgroup)
  have hq : IsCoveringMap
      (QuotientAddGroup.mk : (Fin 2 → ℝ) → ((Fin 2 → ℝ) ⧸ lattice.toAddSubgroup)) :=
    (lattice.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap
  have hp : IsLocalHomeomorph p := hq.id_prod.isLocalHomeomorph
  have hsurj : Function.Surjective p := by
    rintro ⟨x, y⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(x, z), rfl⟩
  let a : E ≃L[ℝ] Qh ℝ (Fin 3) :=
    (LinearEquiv.ofFinrankEq _ _ (by
      simp [E, Module.finrank_prod, finrank_euclideanSpace])).toContinuousLinearEquiv
  exact p.ro0 hp hsurj a
theorem abYk :
    Nonempty (Poincare.Topology.Orientation.ProjectivePlane.aqA X) := by
  let e := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))
  let : T2Space X := e.isEmbedding.t2Space
  let : SecondCountableTopology X := e.isEmbedding.secondCountableTopology
  obtain ⟨P⟩ := abYj
  exact Poincare.Topology.Orientation.ProjectivePlane.jVG P
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
noncomputable def kpn : C(X, R) := by
  let clip : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  have aKo : Qf clip := continuous_projIcc
  have hmem (z : X) : ((fun i => (clip (z.1 i) : ℝ)), z.2) ∈ R := by
    refine ⟨?_, mem_univ _⟩
    have hn : ‖fun i => (clip (z.1 i) : ℝ)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro i
      exact Real.norm_eq_abs _ ▸ abs_le.mpr (clip (z.1 i)).property
    simpa only [mem_closedBall, dist_zero_right] using hn
  exact ⟨fun z => ⟨((fun i => (clip (z.1 i) : ℝ)), z.2), hmem z⟩,
    ((continuous_pi fun i => continuous_subtype_val.comp
      (aKo.comp ((continuous_apply i).comp continuous_fst))).prodMk
        continuous_snd).subtype_mk _⟩
theorem roP (x : R) :
    kpn (x : X) = x := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    have hn : ‖x.val.1‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using x.property.1
    have hi : x.val.1 i ∈ Icc (-1 : ℝ) 1 := by
      have hi := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp hn i
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hi)
    change (projIcc (-1) 1 (by norm_num) (x.val.1 i) : ℝ) = x.val.1 i
    exact congrArg Subtype.val (projIcc_of_mem (by norm_num) hi)
  · rfl
theorem rnQ (x : R) :
    Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)) x) :=
  FundamentalGroup.dJ2
    (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)) kpn
    roP x
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem ach9
    {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (p : ℝ) [Fact (0 < p)] (q : C(X, AddCircle p))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (l7 : ∀ c ∈ ({(a : AddCircle p), (b : AddCircle p)} : Set (AddCircle p)),
      ∀ x : X, q x = c →
        ∃ (d : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
          (G : OpenPartialHomeomorph X V3),
          (d : AddCircle p) = c ∧ ell.contLinear v = 1 ∧
          x ∈ G.source ∧ ell (G x) = 0 ∧
          (∀ j, (e j).symm.trans G ∈ jz V3) ∧
          (∀ y ∈ G.source, q y = ((ell (G y) + d : ℝ) : AddCircle p)) ∧
          ∀ y ∈ G.source, q y = c ↔ ell (G y) = 0) :
    let R := q ⁻¹' AddCircle.nV p a b
    IsCompact R ∧ j3 e R ∧
      frontier R = q ⁻¹' {(a : AddCircle p), (b : AddCircle p)} := by
  let R := q ⁻¹' AddCircle.nV p a b
  let S := q ⁻¹' {(a : AddCircle p), (b : AddCircle p)}
  have hR : IsClosed R :=
    (AddCircle.br5 p a b).isClosed.preimage q.continuous
  have cW : frontier R ⊆ S := by
    have h := q.continuous.frontier_preimage_subset (AddCircle.nV p a b)
    simpa only [AddCircle.dJZ p ha hab.le hb] using h
  have kF (x : X) (hx : x ∈ S) :
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (G : OpenPartialHomeomorph X V3),
        ell.contLinear v = 1 ∧ x ∈ G.source ∧ ell (G x) = 0 ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        ∀ y ∈ G.source, y ∈ R ↔ 0 ≤ ell (G y) := by
    have lX : ∃ theta : ℝ, (theta = a ∨ theta = b) ∧ q x = (theta : AddCircle p) := by
      rcases hx with hx | hx
      · exact ⟨a, Or.inl rfl, hx⟩
      · exact ⟨b, Or.inr rfl, hx⟩
    obtain ⟨theta, ht, hqx⟩ := lX
    have htS : (theta : AddCircle p) ∈
        ({(a : AddCircle p), (b : AddCircle p)} : Set (AddCircle p)) := by
      rcases ht with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨d, ell, v, G, hd, hv, hxG, hzero, hG, hqG, _⟩ :=
      l7 (theta : AddCircle p) htS x hqx
    exact OpenPartialHomeomorph.rnC e p q
      ha hab hb ht hd ell v G hv hxG hzero hG hqG
  have he : j3 e R :=
    ⟨hcover, lV, hR, fun x hx => kF x (cW hx)⟩
  refine ⟨hR.isCompact, he, subset_antisymm cW ?_⟩
  intro x hx
  obtain ⟨ell, v, G, hv, hxG, hzero, _, hset⟩ := kF x hx
  have hxR : x ∈ R := (hset x hxG).mpr (by rw [hzero])
  refine ⟨subset_closure hxR, ?_⟩
  intro hxi
  have hpos := (G.mDM ell v hv hset).apply_mem_iff hxG
  have h : 0 < ell (G x) := hpos.mpr hxi
  rw [hzero] at h
  exact lt_irrefl 0 h
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczC
    {X : Type*} [Qb X] {R : Set X}
    {T Q S K L : Set P2} (hT : c8 P2 T Q) (hQS : Q ⊆ S)
    (c : Bool → P2 → P2) (hc : ∀ i, Qj (c i) source)
    (hQ : ∀ i z, z ∈ source → (c i z ∈ Q ↔ z.1 = 0))
    (hKL : Disjoint K L)
    (hcover : (c false '' source ∪ c true '' source) ∪ (K ∪ L) = S)
    (sign : Bool → Bool)
    (kS : ∀ i, K ∩ (c i '' source) = c i '' arm (adl (sign i)))
    (H₀ : Sq ≃ₜ K) (hH₀ : H₀.f8)
    (hH₀Q : ∀ z : Sq, (H₀ z : P2) ∈ Q ↔ (z : P2).2 = 0)
    (iFK : ∀ t : I, (H₀ ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (sign false)))
    (iFL : ∀ t : I, (H₀ ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (sign true)))
    (H₁ : Sq ≃ₜ L)
    (hH₁Q : ∀ z : Sq, (H₁ z : P2) ∈ Q ↔ (z : P2).2 = 0)
    (gdW : ∀ t : I, (H₁ ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (!(sign false))))
    (rxw : ∀ t : I, (H₁ ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (!(sign true))))
    (old : P2 → X) (hold : Qj old Q) (gey : MapsTo old Q R)
    (rim : C(Q, R)) (lW : ∀ z : Q, (rim z : X) = old z)
    (hnon : ¬ rim.Nullhomotopic)
    (τ : C3 → X) (hτ : Qj τ iG) (hτR : MapsTo τ iG R)
    (h0 : ∀ p ∈ source, old (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, old (c true p) = τ ((p.2, -p.2), p.1))
    (A : Path (bZd τ hτ hτR (bZe false (sign false)))
      (bZd τ hτ hτR (bZe true (sign true))))
    (B : Path (bZd τ hτ hτR (bZe false (!(sign false))))
      (bZd τ hτ hτR (bZe true (!(sign true)))))
    (hA : ∀ t : I, (A t : X) = old (H₀ ⟨(t, 0), t.property, by norm_num⟩))
    (hB : ∀ t : I, (B t : X) = old (H₁ ⟨(t, 0), t.property, by norm_num⟩)) :
    ¬ (A.trans
      (((fyP false (sign false)).map (bZd τ hτ hτR).continuous).trans
        (B.trans ((fyP true (sign true)).map
          (bZd τ hτ hτR).continuous).symm)).symm).Homotopic
            (Path.refl (bZd τ hτ hτR (bZe false (sign false)))) := by
  obtain ⟨hab, hV, hUV, hinter, q, hq, abR⟩ := aczy
    hT hQS c hQ hKL hcover sign kS H₀ hH₀ hH₀Q iFK iFL
  obtain ⟨D₀, P, D₁, hD₀, hP, hD₁, _, _, _, abf⟩ :=
    aczz c hc sign H₁ hH₁Q gdW rxw
  let τ' := bZd τ hτ hτR
  let E₀ := (fyP false (sign false)).map τ'.continuous
  let E₁ := (fyP true (sign true)).map τ'.continuous
  have he₀ (t : I) : (E₀ t : X) = old (D₀ t) := by
    rw [hD₀]
    exact (h0 (0, bYX (!(sign false)) t)
      ⟨by norm_num, fvt _ t⟩).symm
  have he₁ (t : I) : (E₁ t : X) = old (D₁ t) := by
    rw [hD₁]
    exact (h1 (0, bYX (!(sign true)) t)
      ⟨by norm_num, fvt _ t⟩).symm
  have hB' (t : I) : (B t : X) = old (P t) := (hB t).trans (congrArg old (hP t).symm)
  have hcomp (t : I) : ((E₀.trans (B.trans E₁.symm)) t : X) =
      old ((D₀.trans (P.trans D₁.symm)) t) := by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact he₀ _
    · exact hB' _
    · exact he₁ _
  have hq0 : (q 0 : P2) = c false (0, adl (sign false)) :=
    (abR 0).trans (iFK 0)
  have hq1 : (q 1 : P2) = c true (0, adl (sign true)) :=
    (abR 1).trans (iFL 0)
  obtain ⟨J, rho, _, _, jD, aczF⟩ := q4j
    hab hinter hUV hV q hq hq0 hq1 old hold gey (D₀.trans (P.trans D₁.symm)) abf
      A (E₀.trans (B.trans E₁.symm)) (fun t ↦ (hA t).trans (congrArg old (abR t).symm)) hcomp
  intro aag
  have aczG := aczF.trans aag
  let gamma : C(Q2, R) := rim.comp ⟨J, J.continuous⟩
  have ae5 (t : I) : gamma (acZ t) = rho t := by
    apply Subtype.ext
    exact (lW _).trans (jD t).symm
  have hbase : gamma ajf = τ' (bZe false (sign false)) := by
    have hv := (ae5 0).trans rho.source
    simpa using hv
  have hleft : (acZ.map gamma.continuous).toContinuousMap = rho.toContinuousMap :=
    ContinuousMap.ext ae5
  have hright : (Path.refl (gamma ajf)).toContinuousMap =
      (Path.refl (τ' (bZe false (sign false)))).toContinuousMap :=
    ContinuousMap.ext (fun _ ↦ hbase)
  have mJY : gamma.Nullhomotopic := by
    apply dYg
    change (acZ.map gamma.continuous).toContinuousMap.HomotopicRel
      (Path.refl (gamma ajf)).toContinuousMap {0, 1}
    rw [hleft, hright]
    exact aczG
  apply hnon
  have h := mJY.comp_left ⟨J.symm, J.symm.continuous⟩
  have he : gamma.comp ⟨J.symm, J.symm.continuous⟩ = rim := by
    apply ContinuousMap.ext
    intro z
    exact congrArg rim (J.apply_symm_apply z)
  exact he ▸ h
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem rB0
    {X : Type*} [Qb X] {R : Set X} {K Q : Set P2}
    (c : Bool → P2 → P2) (sign : Bool → Bool) (H : Sq ≃ₜ K)
    (hHQ : ∀ z : Sq, (H z : P2) ∈ Q ↔ (z : P2).2 = 0)
    (hleft : ∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (sign false)))
    (hright : ∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (sign true)))
    (old : P2 → X) (hold : Qj old Q) (gey : MapsTo old Q R)
    (τ : C3 → X) (hτ : Qj τ iG) (hτR : MapsTo τ iG R)
    (h0 : ∀ p ∈ source, old (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, old (c true p) = τ ((p.2, -p.2), p.1)) :
    ∃ A : Path (bZd τ hτ hτR (bZe false (sign false)))
      (bZd τ hτ hτR (bZe true (sign true))),
      ∀ t : I, (A t : X) = old (H ⟨(t, 0), t.property, by norm_num⟩) := by
  have acH (i : Bool) : (0, adl (sign i)) ∈ source :=
    b7L (sign i) ⟨by norm_num, rfl⟩
  let A : Path (bZd τ hτ hτR (bZe false (sign false)))
      (bZd τ hτ hτR (bZe true (sign true))) :=
    { toFun t := ⟨old (H ⟨(t, 0), t.property, by norm_num⟩), gey ((hHQ _).mpr rfl)⟩
      continuous_toFun := (hold.comp_continuous
        (continuous_subtype_val.comp (H.continuous.comp (by fun_prop)))
          (fun _ ↦ (hHQ _).mpr rfl)).subtype_mk _
      source' := Subtype.ext ((congrArg old (hleft 0)).trans (h0 _ (acH false)))
      target' := Subtype.ext ((congrArg old (hright 0)).trans (h1 _ (acH true))) }
  exact ⟨A, fun _ ↦ rfl⟩
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.bRr
open aef bVn
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "Ann" => m9 8 1
variable {c : Bool → P2 → P2} {D T : Set P2} (E : bRr c D T)
  (N : cqc E.hole)
theorem aczX {X : Type*} {f g : P2 → X} {τ : C3 → X} {R : Set X}
    (hf : MapsTo f (T \ interior D) R) (hτ : MapsTo τ iG R)
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x) : MapsTo g Ann R := by
  intro x hx
  obtain ⟨i, y, hy⟩ := mem_iUnion.mp (N.gZw.symm.subset (mem_univ ⟨x, hx⟩))
  have heq : (N.copy i y : P2) = x := congrArg Subtype.val hy
  rw [← heq, aas]
  cases i with
  | inl k => exact hf ⟨E.bUc k y.property.1, y.property.2⟩
  | inr b =>
    apply hτ
    apply (brR E.s0 E.s1 _).mpr
    exact (b3q (show (1 / 4 : ℝ) ≤ 1 by norm_num) b).2 y.property
theorem aczY {X : Type*} {f g : P2 → X} {τ : C3 → X} {Q : Set X}
    (hD : c8 P2 D (frontier D))
    (hcQ : ∀ j p, p ∈ source → (c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hf : ∀ x ∈ T \ interior D, f x ∈ Q ↔ x ∈ frontier T ∪ frontier D)
    (hτ : ∀ z ∈ iG, τ z ∈ Q ↔ z.2 = 0 ∨ z.2 = 1)
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x) :
    ∀ x ∈ Ann, g x ∈ Q ↔ depth 8 x = -1 ∨ depth 8 x = 1 := by
  have hout := E.rCI N hcQ hdis
  intro x hx
  obtain ⟨i, y, hy⟩ := mem_iUnion.mp (N.gZw.symm.subset (mem_univ ⟨x, hx⟩))
  have heq : (N.copy i y : P2) = x := congrArg Subtype.val hy
  rw [← heq, aas]
  cases i with
  | inl k =>
    change f y ∈ Q ↔ _
    rw [hf y ⟨E.bUc k y.property.1, y.property.2⟩,
      hout.1 k y, N.ngp hD k y]
    rfl
  | inr b =>
    change (τ ∘ aBL E.s0 E.s1) (alternate (1 / 4) b y) ∈ Q ↔ _
    rw [q1L τ hτ E.s0 E.s1 _
      ((b3q (show (1 / 4 : ℝ) ≤ 1 by norm_num) b).2 y.property),
      hout.2 b y]
    simp only [alternate, N.rCs b y, or_false]
theorem aczZ {X : Type*} {f g : P2 → X} {τ : C3 → X} (F : Bool → Set X)
    (hD : c8 P2 D (frontier D))
    (hcQ : ∀ j p, p ∈ source → (c j p ∈ frontier T ↔ p.1 = 0 ∨ p.1 = 1))
    (hdis : Disjoint (c false '' source) (c true '' source))
    (hf0 : ∀ x ∈ T \ interior D, x ∈ frontier T → f x ∈ F false)
    (hf1 : ∀ x ∈ T \ interior D, x ∈ frontier D → f x ∈ F true)
    (hτ : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ F false)
    (aas : ∀ i (x : E.hole.aqs i), g (N.copy i x) =
      bgv f (τ ∘ aBL E.s0 E.s1) i x) :
    (∀ x ∈ Ann, depth 8 x = -1 → g x ∈ F false) ∧
    (∀ x ∈ Ann, depth 8 x = 1 → g x ∈ F true) := by
  have hout := E.rCI N hcQ hdis
  constructor
  · intro x hx ahb
    obtain ⟨i, y, hy⟩ := mem_iUnion.mp (N.gZw.symm.subset (mem_univ ⟨x, hx⟩))
    have heq : (N.copy i y : P2) = x := congrArg Subtype.val hy
    rw [← heq] at ahb ⊢
    rw [aas]
    cases i with
    | inl k =>
      exact hf0 y ⟨E.bUc k y.property.1, y.property.2⟩
        ((hout.1 k y).mp ahb)
    | inr b =>
      apply aa4m τ hτ E.s0 E.s1
      · exact (b3q (show (1 / 4 : ℝ) ≤ 1 by norm_num) b).2 y.property
      · exact (hout.2 b y).mp ahb
  · intro x hx ahb
    obtain ⟨i, y, hy⟩ := mem_iUnion.mp (N.gZw.symm.subset (mem_univ ⟨x, hx⟩))
    have heq : (N.copy i y : P2) = x := congrArg Subtype.val hy
    rw [← heq] at ahb ⊢
    rw [aas]
    cases i with
    | inl k =>
      exact hf1 y ⟨E.bUc k y.property.1, y.property.2⟩
        ((N.ngp hD k y).mp ahb)
    | inr b => exact (N.rCs b y ahb).elim
end PoincareMT.aY.dO.bRr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qe ℝ U]
  [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxc
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {face : Finset V} (gZl : face ∈ K.faces)
    (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {R wS W : Set M} (hF : wS = frontier R ∩ W)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (afW : MapsTo j K₁.space (frontier (t.projection ⁻¹' R)))
    (Q : Qa t.Carrier E)
    (B : Qa s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz E)
    (htarget : Q.target = B.target)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (hmark : Q.source ⊆ t.projection ⁻¹' W)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target)
    (n8 : ∀ x ∈ convexHull ℝ (face : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (oq : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ τ, IsOpen (U τ))
    (alI : ∀ τ : K.faces, MapsTo j (convexHull ℝ (τ.val : Set V)) (U τ)) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (A : AffineSubspace ℝ E)
      (P P₀ : SimplicialComplex ℝ E) (L : K₀.faces → SimplicialComplex ℝ E) (ε : ℝ),
      ell.toAffineMap.linear ≠ 0 ∧ (A : Set E) = {z | ell z = 0} ∧
      A.direction = ell.toAffineMap.linear.ker ∧ 0 < ε ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (j '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (j '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space ∧ P.space ⊆ A ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
          convexHull ℝ (τ.val : Set V) ∩ B.source) ∩ J.space ∧
        (∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧ (L τ).space ⊆ A) ∧
      ∃ R₀ T T₀ : SimplicialComplex ℝ E,
        R₀.faces.Finite ∧ R₀.aqi J ∧ T ≤ R₀ ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : aCl J.space P₀.space ε,
          R₀.n9 (H.map 1) ∧
          (∀ a z, ell (H.map a z) = ell z) ∧
          (∃ V : SimplicialComplex ℝ E,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          (∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set E) ∪ (b : Set E)) = A ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set E))))
                (convexHull ℝ (b : Set E))) ∧
          ∃ G : I → t.Carrier ≃ₜ t.Carrier,
            Qf (fun z : I × t.Carrier => G z.1 z.2) ∧
            Qf (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ a, EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source) ∧
            (∀ a, EqOn (G a) id (Q.symm '' J.space)ᶜ) ∧
            (∀ a, EqOn (G a) id (j '' K₀.space)) ∧
            (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G a) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
              (G a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).toOpenPartialHomeomorph.trans (t.charts l)) ∈
                jz E) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈
                jz E) ∧
            ∀ a τ, MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
  classical
  let : Finite K.faces := hK.to_subtype
  have nfU (x : V) (hx : x ∈ K₁.space) :
      step.projection (step.inclusion (j x)) ∈ frontier (s.projection ⁻¹' R) := by
    have ag8 := afW hx
    rw [step.frontier_preimage R] at ag8
    exact ag8
  have fq : ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
      (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
      ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0 := by
    rcases oq with lU | fq
    · obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces gZl
      have hxσ : x ∈ convexHull ℝ (face : Set V) := subset_convexHull ℝ _ hx
      have hxK₁ : x ∈ K₁.space := hsource.symm.subset (Or.inr hxσ)
      exact False.elim ((nfU x hxK₁).2 (lU (hmaps (n8 x hxσ).1)))
    · exact fq
  obtain ⟨ell, hell, kF, cW⟩ := fq
  obtain ⟨A, hAs, ksC⟩ := ell.toAffineMap.abhL hell
  have cSz : ∀ x ∈ K₁.space, j x ∈ Q.source → Q (j x) ∈ A := by
    intro x hx hxQ
    change Q (j x) ∈ (A : Set E)
    rw [hAs]
    change ell (Q (j x)) = 0
    rw [hval]
    exact (cW _ (hmaps hxQ)).mp (nfU x hx)
  have h9Q : ∀ x ∈ K₀.space,
      step.projection (step.inclusion (j x)) ∈ B.source →
        B (step.projection (step.inclusion (j x))) ∈ A := by
    intro x hx hxB
    change B (step.projection (step.inclusion (j x))) ∈ (A : Set E)
    rw [hAs]
    exact (cW _ hxB).mp
      (nfU x (SimplicialComplex.zV hK₀ hx))
  let Z (τ : K.faces) : Set t.Carrier := j '' convexHull ℝ (τ.val : Set V)
  have hZ (τ : K.faces) : Qg (Z τ) :=
    (τ.val.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hj.continuousOn.mono (K.convexHull_subset_space τ.property))
  obtain ⟨ε, hε, aby⟩ := Q.symm.mV4
    (J.adC hJ) hJQ Z U hZ hU
    (fun τ => by rintro _ ⟨x, hx, rfl⟩; exact alI τ hx)
  have r8 : e5 s.charts
      ((step.projection ∘ step.inclusion) ∘ j) K.space :=
    hj.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ => congrFun (step.ci8 k) x)
  obtain ⟨P, P₀, L, hP, hP₀, hPs, a55, aGq, hPJ, bpA, hPA, hL,
    R₀, T, T₀, hR₀, dtQ, hT, hTs, hT₀, cK7, kL,
    H, a18, eDB, bUh, bUM⟩ :=
    abg1 K K₀ K₁ hK hK₀ hK₁ hj r8 face hsource
      Q B hQ hB J hJ hcv hJQ (hJQ.trans htarget.subset)
      (fun x hx _ => (n8 x hx).2) A cSz h9Q hε
  have ju (a : I) (z : E) : ell (H.map a z) = ell z := by
    apply (H.map a).abhM ell.toAffineMap
    intro y
    rw [← ksC]
    exact eDB a y
  have j4 : ∀ z ∈ Q.target, Q.symm z ∈ t.projection ⁻¹' R ↔ 0 ≤ ell z := by
    intro z hz
    rw [step.c5z R]
    change step.projection (step.inclusion (Q.symm z)) ∈ s.projection ⁻¹' R ↔ _
    calc
      step.projection (step.inclusion (Q.symm z)) ∈ s.projection ⁻¹' R ↔
          0 ≤ ell (B (step.projection (step.inclusion (Q.symm z)))) :=
        kF _ (hmaps (Q.map_target hz))
      _ ↔ 0 ≤ ell z := by rw [← hval, Q.right_inv hz]
  have eia : t.projection ⁻¹' wS =
      frontier (t.projection ⁻¹' R) ∩ t.projection ⁻¹' W := by
    rw [hF, preimage_inter, t.bNu R]
  have hsupport : Q.symm '' J.space ⊆ t.projection ⁻¹' W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmark (Q.map_target (hJQ hz))
  obtain ⟨G, hG, apS, hzero, hGQ, anQ, auI, _, _,
    bEa, anu, eib⟩ :=
    H.mXm J hJ Q.symm hJQ (aGq.trans (hPJ.trans hJQ))
      t.charts t.compatible hQ j4
      (fun a z => by change 0 ≤ ell (H.map a z) ↔ 0 ≤ ell z; rw [ju]) eia hsupport
  have oA (a : I) : EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source := hGQ a
  have hprefix (a : I) : EqOn (G a) id (j '' K₀.space) :=
    Q.symm.mV6 hJQ a55 (auI a) (anQ a)
  have aas (a : I) (τ : K.faces) :
      MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
    intro x hx
    exact aby (H.map a) (G a) (oA a) (anQ a)
      (fun z _ => H.small a z) τ (mem_image_of_mem j hx)
  exact ⟨ell, A, P, P₀, L, ε, hell, hAs, ksC, hε,
    hP, hP₀, hPs, a55, aGq, hPJ, bpA, hPA, hL,
    R₀, T, T₀, hR₀, dtQ, hT, hTs, hT₀, cK7, kL,
    H, a18, ju, bUh, bUM,
    G, hG, apS, hzero, oA, anQ, hprefix, bEa, anu, eib, aas⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qe ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
set_option maxHeartbeats 800000 in
theorem Step.acxU
    (step : Step s t) {R wS : Set M} (he : PoincareMT.aY.j3 e R)
    (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    (Source : SimplicialComplex ℝ P2) (axH : Source.faces.Finite)
    (acxV : Source.space = Ann)
    {j : P2 → t.Carrier} (hj : e5 t.charts j Ann)
    (hemb : IsEmbedding (fun z : Ann => j z))
    (hDR : MapsTo j Ann (t.projection ⁻¹' R))
    (kZ : ∀ z : Ann, j z ∈ frontier (t.projection ⁻¹' R) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    (hmark : MapsTo j Rim (t.projection ⁻¹' wS))
    (a b : Ann) (hab : a ≠ b) (bG7 : (a : P2) ∈ Rim)
    (hpair : step.projection (step.inclusion (j a)) =
      step.projection (step.inclusion (j b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (j a)) ∈ W)
    (ε : ℝ) (hε : 0 < ε) :
    Nonempty (bbC step j R wS a b W ε) := by
  classical
  let p := step.projection ∘ step.inclusion
  obtain ⟨dhu, iVC, bUO⟩ := mXr hF hopen
  have mZg : p (j a) ∈ s.projection ⁻¹' dhu := by
    change s.projection (step.projection (step.inclusion (j a))) ∈ dhu
    rw [← step.bKi]
    exact (bUO.subset (hmark bG7)).2
  obtain ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, akn, bfn, _,
    wD, cW, aer, acxW, aKo⟩ :=
    step.acxR he Source axH acxV
      hj hemb hDR kZ a b hab ((kZ a).mpr bG7) hpair
      (hW.inter (iVC.preimage s.projection.continuous)) ⟨haW, mZg⟩
  have hQw : Q.source ⊆ w.target := fun _ hz => (hQW hz).2
  have bPz : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  obtain ⟨r₀, J, hr₀, hJ, hJs, hJQ, _, _⟩ :=
    SimplicialComplex.ef5 Q.open_target bPz
  have hcv : Convex ℝ J.space := hJs.symm ▸ convex_closedBall (0 : V3) (3 * r₀)
  have bQY : (0 : V3) ∈ interior J.space := by
    rw [hJs]
    apply ball_subset_interior_closedBall
    simpa only [mem_ball, dist_self] using (show 0 < 3 * r₀ by positivity)
  obtain ⟨B, q, hB, hBs, hq, hqi, hqD, hright, hleft, aEo⟩ := aKo J hJ hJQ
  let height : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    c.toContinuousLinearMap
  obtain ⟨P, hP, hPs⟩ := B.co9 hB height.toLinearMap.toAffineMap 0
  have hPB : P.space ⊆ B.space := hPs.subset.trans inter_subset_left
  have hBJ : B.space ⊆ J.space := hBs.subset.trans inter_subset_right
  have oW : P.space ⊆ {z | height z = 0} := fun _ hz => (hPs.subset hz).2
  have a95 : ∃ z : V3, height z = 0 ∧ ell z ≠ 0 := by
    refine ⟨c.symm ((0, 0), 1), ?_, ?_⟩
    · change (c (c.symm ((0, 0), 1))).1.1 = 0
      rw [c.apply_symm_apply]
    · change (c (c.symm ((0, 0), 1))).2 ≠ 0
      rw [c.apply_symm_apply]
      exact one_ne_zero
  let T := w.right.trans Q
  have hTQ : T.target = Q.target := by
    change Q.target ∩ Q.symm ⁻¹' w.right.target = Q.target
    apply inter_eq_left.mpr
    intro z hz
    exact w.bG6.symm.subset (hQw (Q.map_target hz))
  have hJT : J.space ⊆ T.target := hJQ.trans hTQ.symm.subset
  have hTp (x : t.Carrier) : T x = Q (p x) := congrArg Q (congrFun w.arF x)
  have hbT : j b ∈ T.source := by
    refine ⟨hb, ?_⟩
    change w.right (j b) ∈ Q.source
    rw [congrFun w.arF]
    change step.projection (step.inclusion (j b)) ∈ Q.source
    exact hpair ▸ haQ
  have bx7 : (0 : V3) ∈ B.space := by
    apply hBs.symm.subset
    refine ⟨⟨j b, ⟨mem_image_of_mem j b.property, hbT⟩, ?_⟩, interior_subset bQY⟩
    rw [hTp]
    exact (congrArg Q hpair).symm.trans hQzero
  have gaT (z : V3) (hz : z ∈ B.space) : z ∈ P.space ↔ q z ∈ Rim := by
    have hzT := hright z hz
    have arA := cW (p (j (q z))) (by
      have h := hzT.1.2
      change w.right (j (q z)) ∈ Q.source at h
      rwa [congrFun w.arF] at h)
    have hzero : height z = 0 ↔ q z ∈ Rim := by
      change (c z).1.1 = 0 ↔ depth 8 (q z) = -1 ∨ depth 8 (q z) = 1
      have bwr : Q (p (j (q z))) = z := (hTp _).symm.trans hzT.2
      simpa only [bwr] using arA.symm.trans (acxW ⟨q z, hqD hz⟩)
    rw [hPs]
    exact (and_iff_right hz).trans hzero
  have acxX : Rim ⊆ Ann := by
    intro z hz
    apply arO.mpr
    rcases hz with hz | hz <;> rw [hz] <;> norm_num
  have hPr : P.space = T '' (j '' Rim ∩ T.source) ∩ J.space := by
    apply Subset.antisymm
    · intro z hz
      have hzB := hPB hz
      exact ⟨⟨j (q z),
        ⟨mem_image_of_mem j ((gaT z hzB).mp hz), (hright z hzB).1⟩,
        (hright z hzB).2⟩, hBJ hzB⟩
    · rintro z ⟨⟨x, ⟨⟨u, hu, rfl⟩, huT⟩, huz⟩, hzJ⟩
      have huD := acxX hu
      have hzB : z ∈ B.space := hBs.symm.subset
        ⟨⟨j u, ⟨mem_image_of_mem j huD, huT⟩, huz⟩, hzJ⟩
      apply (gaT z hzB).mpr
      have hqz : q z = u := by
        rw [← huz]
        exact hleft u huD huT (huz.symm ▸ hzJ)
      exact hqz.symm ▸ hu
  obtain ⟨ρ, C₀, hρ, hclosed, hC₀, ad6, _⟩ :=
    mWq J B hB bQY
  have hCB : C₀.space ⊆ B.space := ad6.subset.trans sdiff_subset
  obtain ⟨u, ⟨N₀, hN₀, mZh, mZi⟩, huq, _, _⟩ :=
    hq.ds8 J hJ hBJ isOpen_univ (subset_univ _)
  obtain ⟨N, hN, hNJ, hNN₀⟩ := J.dgp N₀ hJ hN₀ mZh.symm
  have huN := hNN₀.a50 mZi
  have hNs : N.space = J.space := hNJ.aaN
  have cvy := rbD N B P C₀ hN hB hP hC₀
    (hNs.symm ▸ hcv) hPB (hBJ.trans hNs.symm.subset)
    (hCB.trans (hBJ.trans hNs.symm.subset)) height ell oW a95
  rw [hNs] at cvy
  obtain ⟨R₀, B₀, K, K₀, L, hR₀, iVD, fwx, dTf, gV2, hKs,
    brl, aw5, kL, hL, hLs, _, _, _, cpz⟩ := cvy
  have klv : B₀.n9 q :=
    (show B₀.n9 u from fun face n8 =>
      (iVD.a50 huN) face (fwx n8)).congr
        (fun x hx => huq (dTf.subset hx))
  obtain ⟨H, a18, ju, hsign, hzero, q7, mZj, _, arx⟩ := cpz ε hε
  have j4 : ∀ z ∈ T.target,
      T.symm z ∈ t.projection ⁻¹' R ↔ 0 ≤ height z := by
    intro z hz
    have hzQ := hTQ.subset hz
    have e3E : Q.symm z ∈ w.right.target :=
      w.bG6.symm.subset (hQw (Q.map_target hzQ))
    have r8 : p (T.symm z) = Q.symm z :=
      (congrFun w.arF _).symm.trans (w.right.right_inv e3E)
    rw [step.c5z R]
    change p (T.symm z) ∈ s.projection ⁻¹' R ↔ 0 ≤ height z
    rw [r8, wD _ (Q.map_target hzQ), Q.right_inv hzQ]
    rfl
  have eia : t.projection ⁻¹' wS =
      frontier (t.projection ⁻¹' R) ∩ t.projection ⁻¹' dhu := by
    rw [bUO, preimage_inter, t.bNu R]
  have hsupport : T.symm '' J.space ⊆ t.projection ⁻¹' dhu := by
    rintro x ⟨z, hz, rfl⟩
    have hzQ := hJQ hz
    have e3E := w.bG6.symm.subset (hQw (Q.map_target hzQ))
    change t.projection (w.right.symm (Q.symm z)) ∈ dhu
    rw [step.bKi]
    have hp : p (w.right.symm (Q.symm z)) = Q.symm z :=
      (congrFun w.arF _).symm.trans (w.right.right_inv e3E)
    change s.projection (p (w.right.symm (Q.symm z))) ∈ dhu
    rw [hp]
    exact (hQW (Q.map_target hzQ)).1.2
  obtain ⟨G, hG, apS, aoQ, hGT, anQ, dgq, _, _, bEa, anu, f9S⟩ :=
    H.mXm J hJ T.symm hJT (hCB.trans (hBJ.trans hJT))
      t.charts t.compatible (fun k => (bfn k).2) j4
      (fun u z => by change 0 ≤ height (H.map u z) ↔ 0 ≤ height z; rw [ju])
      eia hsupport
  have bU0 (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply anQ u
    rintro ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp w.disjoint hx (T.map_target (hJT hz)).1
  have acxY (y : s.Carrier) (hy : y ∈ Q.source) :
      s.projection y ∈ wS ↔ (c (Q y)).1.1 = 0 := by
    rw [bUO]
    change s.projection y ∈ frontier R ∧ s.projection y ∈ dhu ↔ _
    have hv : s.projection y ∈ dhu := (hQW hy).1.2
    rw [and_iff_left hv]
    have hf := cW y hy
    rwa [s.bNu R] at hf
  exact ⟨{
    window := w, coordinates := c, chart := Q
    iT6 := ha, iT7 := hb, point := haQ, centered := hQzero
    bc4 := fun _ hz => ⟨(hQW hz).1.1, hQw hz⟩
    dZf := akn, iT8 := bfn
    ksG := wD, nf3 := cW, acxZ := acxY
    ges := aer
    support := J, source := B, boundary := P, fixed := C₀
    cw8 := R₀, arP := B₀, dvG := K, dvH := K₀, line := L
    parameter := q, radius := ρ, radius_pos := hρ
    duA := hJ, fv0 := hcv, aTZ := hJQ
    cWd := bQY, eDz := hclosed
    a9B := hB, ayU := hBs, a3y := bx7
    khm := hP, ksH := hPs, bh4 := hPr
    iT9 := hC₀, bU8 := ad6
    f9Q := hq, c49 := hqi, i2L := hqD
    fuN := hright, f8j := hleft, fuO := gaT
    fv3 := aEo
    ci7 := hR₀, subdivision := iVD.trans hNJ
    bQ7 := fwx, bKl := dTf, bYV := klv
    bwS := gV2, i0n := hKs, cw5 := brl, nf4 := aw5
    eDy := kL, acx0 := hL, acx1 := hLs
    motion := H, bQ6 := a18, height := ju
    signs := fun v hv hn u => (hsign v hv hn u).2
    gVe := hzero, ehi := q7, nf5 := mZj
    position := arx
    ambient := G, continuous := hG, bp3 := apS, zero := aoQ
    formula := hGT, outside := anQ, eio := dgq, dhn := bU0
    region := fun u => (bEa u).1
    frontier := fun u => (bEa u).2.1
    mark := fun u => (bEa u).2.2
    fvX := anu, bbs := f9S }⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qe ℝ U]
  [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxg
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {face : Finset V} (gZl : face ∈ K.faces)
    (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {boundary : Set V} (lW : boundary ⊆ K₀.space)
    {R wS : Set M} (hF : wS ⊆ frontier R)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary)
    (Q : Qa t.Carrier E)
    (B : Qa s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz E)
    (htarget : Q.target = B.target)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target)
    (n8 : ∀ x ∈ convexHull ℝ (face : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (oq : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ τ, IsOpen (U τ))
    (alI : ∀ τ : K.faces, MapsTo j (convexHull ℝ (τ.val : Set V)) (U τ)) :
    ∃ (cjx P P₀ : SimplicialComplex ℝ E)
      (L : K₀.faces → SimplicialComplex ℝ E) (ε : ℝ),
      cjx.faces.Finite ∧ Convex ℝ cjx.space ∧ cjx.space ⊆ J.space ∧
      (∀ x ∈ convexHull ℝ (face : Set V),
        x ∉ K₀.space → Q (j x) ∈ interior cjx.space) ∧ 0 < ε ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (j '' K₁.space ∩ Q.source) ∩ cjx.space ∧
      P₀.space = Q '' (j '' K₀.space ∩ Q.source) ∩ cjx.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ cjx.space ∧
      P.space ∩ frontier cjx.space ⊆ P₀.space ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
          convexHull ℝ (τ.val : Set V) ∩ B.source) ∩ cjx.space ∧
        ∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧
      ∃ R₀ T T₀ : SimplicialComplex ℝ E,
        R₀.faces.Finite ∧ R₀.aqi cjx ∧ T ≤ R₀ ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : aCl cjx.space P₀.space ε,
          R₀.n9 (H.map 1) ∧
          (∃ V : SimplicialComplex ℝ E,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          (∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set E) ∪ (b : Set E)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set E))))
                (convexHull ℝ (b : Set E))) ∧
          ∃ G : I → t.Carrier ≃ₜ t.Carrier,
            Qf (fun z : I × t.Carrier => G z.1 z.2) ∧
            Qf (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ a, EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source) ∧
            (∀ a, EqOn (G a) id (Q.symm '' cjx.space)ᶜ) ∧
            (∀ a, EqOn (G a) id (j '' K₀.space)) ∧
            (∀ a, EqOn (G a) id (frontier (t.projection ⁻¹' R))) ∧
            (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).toOpenPartialHomeomorph.trans (t.charts l)) ∈
                jz E) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈
                jz E) ∧
            ∀ a τ, MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
  classical
  let : Finite K.faces := hK.to_subtype
  obtain ⟨cjx, gZm, ksD, gZn, hfree, acxh⟩ :=
    step.acxb K K₀ gZl lW hjR kZ Q B hval hmaps
      J hJ hcv n8 oq
  have gZo : cjx.space ⊆ Q.target := gZn.trans hJQ
  have acxi : cjx.space ⊆ B.target := gZo.trans htarget.subset
  let A (τ : K.faces) : Set t.Carrier := j '' convexHull ℝ (τ.val : Set V)
  have hA (τ : K.faces) : Qg (A τ) :=
    (τ.val.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hj.continuousOn.mono (K.convexHull_subset_space τ.property))
  obtain ⟨ε, hε, aby⟩ := Q.symm.mV4
    (cjx.adC gZm) gZo A U hA hU
    (fun τ => by rintro _ ⟨x, hx, rfl⟩; exact alI τ hx)
  have r8 : e5 s.charts
      ((step.projection ∘ step.inclusion) ∘ j) K.space :=
    hj.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ => congrFun (step.ci8 k) x)
  obtain ⟨P, P₀, L, hP, hP₀, hPs, a55, aGq, hPJ, cW, hL,
    R₀, T, T₀, hR₀, dtQ, hT, hTs, hT₀, cK7, kL,
    H, a18, bUh, bUM⟩ :=
    q7k K K₀ K₁ hK hK₀ hK₁ hj r8 face hsource
      Q B hQ hB cjx gZm ksD gZo acxi hfree hε
  have acxj : Q.source ⊆ interior (t.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        cjx.space ⊆ {z | 0 ≤ ell z} ∧
        ∀ z ∈ Q.target, Q.symm z ∈ t.projection ⁻¹' R ↔ 0 ≤ ell z := by
    rcases acxh with ⟨_, lU⟩ | ⟨ell, hell, hJs, kF, _⟩
    · exact Or.inl lU
    · refine Or.inr ⟨ell, hell, hJs.subset.trans inter_subset_right, ?_⟩
      intro z hz
      simpa only [Q.right_inv hz] using kF (Q.symm z) (Q.map_target hz)
  have eia : t.projection ⁻¹' wS ⊆ frontier (t.projection ⁻¹' R) := by
    rw [t.bNu R]
    exact preimage_mono hF
  obtain ⟨G, hG, apS, hzero, hGQ, anQ, auI, _, _,
    bpx, bEa, anu, eib⟩ :=
    H.iTO cjx gZm Q.symm gZo
      (aGq.trans (hPJ.trans gZo)) t.charts t.compatible hQ eia acxj
  have oA (a : I) : EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source :=
    hGQ a
  have hprefix (a : I) : EqOn (G a) id (j '' K₀.space) :=
    Q.symm.mV6 gZo a55 (auI a) (anQ a)
  have aas (a : I) (τ : K.faces) :
      MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
    intro x hx
    exact aby (H.map a) (G a) (oA a) (anQ a)
      (fun z _ => H.small a z) τ (mem_image_of_mem j hx)
  exact ⟨cjx, P, P₀, L, ε, gZm, ksD, gZn, hfree, hε,
    hP, hP₀, hPs, a55, aGq, hPJ, cW, hL,
    R₀, T, T₀, hR₀, dtQ, hT, hTs, hT₀, cK7, kL,
    H, a18, bUh, bUM, G, hG, apS, hzero, oA, anQ,
    hprefix, bpx, bEa, anu, eib, aas⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem aH5.kkw
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {aqs a3C : Set E} [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    (M : aH5 e f aqs a3C R) (hf : e5 e f aqs)
    (i : M.Index) (hi : M.mate i ≠ i) :
    ∃ (P Q : SimplicialComplex ℝ E) (U V : Set aqs) (O : Set X)
        (B : f '' M.pieces i → Qa X V3),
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
      O ∩ (f '' P.space ∩ f '' Q.space) = f '' M.pieces i ∧
      ∀ y : f '' M.pieces i,
        (y : X) ∈ (B y).source ∧ (B y).source ⊆ O ∧
        (∀ k, (e k).symm.trans (B y) ∈ jz V3) ∧
        (∀ z ∈ (B y).source, z ∈ f '' P.space ↔ B y z 0 = 0 ∧ z ∈ R) ∧
        (∀ z ∈ (B y).source, z ∈ f '' Q.space ↔ B y z 1 = 0 ∧ z ∈ R) ∧
        (∀ z ∈ (B y).source,
          z ∈ f '' M.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
        ((B y).source ⊆ interior R ∨
          ((∀ z ∈ (B y).source, z ∈ R ↔ 0 ≤ B y z 2) ∧
            ∀ z ∈ (B y).source, z ∈ frontier R ↔ B y z 2 = 0)) := by
  classical
  obtain ⟨P, Q, U, V, O, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
      hO, hTO, kL, hinter⟩ := M.mZB hf i hi
  have mZG : InjOn f P.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hPi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have mZH : InjOn f Q.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hQi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have abp (y : f '' M.pieces i) : ∃ T : Qa X V3,
      (y : X) ∈ T.source ∧ T.source ⊆ O ∧
      (∀ k, (e k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ f '' P.space ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' Q.space ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' M.pieces i ↔ z ∈ R ∧ T z 0 = 0 ∧ T z 1 = 0) ∧
      (T.source ⊆ interior R ∨
        ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
          ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) := by
    obtain ⟨x, hx, hxy⟩ := y.property
    let a : M.graph.space := ⟨x, M.c6a i hx⟩
    have haQ : (M.ae4 a : E) ∈ Q.space := hmQ ((M.bU3 i a).mp hx)
    have hne : x ≠ (M.ae4 a : E) := (M.free a).symm
    have hval : f x = f (M.ae4 a) := (M.value a).symm
    obtain ⟨C⟩ := M.crossings x (M.space.subset a.property).1 (M.ae4 a) (M.space.subset (M.ae4 a).property).1 hne hval
    obtain ⟨T, hxT, mZI, lV, hleft, hright, mJ, wD, _⟩ :=
      C.mZJ hf (P.adC hP)
        (Q.adC hQ) hPD hQD mZG mZH (hiP hx) haQ hval
        hO (hTO ⟨x, hx, rfl⟩) kL hinter
    exact ⟨T, hxy ▸ hxT, mZI, lV, hleft, hright, mJ, wD⟩
  choose B hB using abp
  exact ⟨P, Q, U, V, O, B, hP, hQ, hPD, hQD, hPQ, hU, hV,
    hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
    hO, hTO, kL, hinter, hB⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem keo
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {W : Set E} {Z : Set F} {a b : E} {c d : F} {f : E → X} {g : F → X}
    (hW : c8 ℝ W {a, b}) (hZ : c8 ℝ Z {c, d})
    (hf : e5 e f W) (hg : e5 e g Z)
    (hfi : InjOn f W) (hgi : InjOn g Z) (himage : f '' W = g '' Z) :
    ∃ H : W ≃ₜ Z, H.f8 ∧ ∀ x : W, f x = g (H x) := by
  classical
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ.isCompact
  let G := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let gr : Z ≃ₜ (g '' Z) := G.trans (Homeomorph.setCongr (image_eq_range g Z).symm)
  have hfr : MapsTo f W (g '' Z) := fun x hx ↦ himage.subset ⟨x, hx, rfl⟩
  let k : E → F := fun x ↦ if hx : x ∈ W then gr.symm ⟨f x, hfr hx⟩ else 0
  have aCY (x : W) : k x = (gr.symm ⟨f x, hfr x.property⟩ : F) := by
    simp only [k, dif_pos x.property]
  have hkc : MapsTo k W Z := by
    intro x hx
    rw [aCY ⟨x, hx⟩]
    exact (gr.symm ⟨f x, hfr hx⟩).property
  have hvalue (x : E) (hx : x ∈ W) : g (k x) = f x := by
    rw [aCY ⟨x, hx⟩]
    exact congrArg Subtype.val (gr.apply_symm_apply ⟨f x, hfr hx⟩)
  have c9r : Qj k W := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (gr.symm.continuous.comp
      (hf.continuousOn.domRestrict.subtype_mk (fun x ↦ hfr x.property)))
    convert h using 1
    funext x
    exact aCY x
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJW, _⟩, _⟩, _⟩ := hW
  have hk : fF k W := by
    rw [← hJW]
    exact hg.a4T he hgi J hJ (c9r.mono hJW.subset)
      (fun _ hx ↦ hkc (hJW.subset hx))
      ((hf.restrict_finite J hJ hJW.subset).congr
        (fun x hx ↦ (hvalue x (hJW.subset hx)).symm))
  have hki : InjOn k W := by
    intro x hx y hy hxy
    apply hfi hx hy
    rw [← hvalue x hx, ← hvalue y hy, hxy]
  have aMM : k '' W = Z := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hkc hx
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := himage.symm.subset ⟨y, hy, rfl⟩
      exact ⟨x, hx, hgi (hkc hx) hy ((hvalue x hx).trans hxy)⟩
  obtain ⟨H, hH, anh⟩ := hk.akI hki
  refine ⟨H.trans (Homeomorph.setCongr aMM), hH.setCongr rfl aMM, ?_⟩
  intro x
  change f x = g (H x)
  rw [anh x, hvalue x x.property]
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
theorem rzE
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d r : Set E} {c q : Set F} {f : E → X} {g : F → X}
    (hd : c8 P2 d r) (hc : c8 P2 c q)
    (hf : e5 e f d) (hg : e5 e g c)
    (hfi : InjOn f d) (hgi : InjOn g c) (lW : f '' r = g '' q) :
    ∃ H : r ≃ₜ q, H.f8 ∧ ∀ x : r, f x = g (H x) := by
  classical
  let : CompactSpace c := isCompact_iff_compactSpace.mp hc.isCompact
  let G := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let gr : c ≃ₜ (g '' c) := G.trans (Homeomorph.setCongr (image_eq_range g c).symm)
  have hfr : MapsTo f r (g '' c) := by
    intro x hx
    exact image_mono hc.1 (lW.subset ⟨x, hx, rfl⟩)
  let k : E → F := fun x => if hx : x ∈ r then gr.symm ⟨f x, hfr hx⟩ else 0
  have aCY (x : r) : k x = (gr.symm ⟨f x, hfr x.property⟩ : F) := by
    simp only [k, dif_pos x.property]
  have hkc : MapsTo k r c := by
    intro x hx
    rw [aCY ⟨x, hx⟩]
    exact (gr.symm ⟨f x, hfr hx⟩).property
  have hvalue (x : E) (hx : x ∈ r) : g (k x) = f x := by
    rw [aCY ⟨x, hx⟩]
    exact congrArg Subtype.val (gr.apply_symm_apply ⟨f x, hfr hx⟩)
  have c9r : Qj k r := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (gr.symm.continuous.comp
      ((hf.continuousOn.mono hd.1).domRestrict.subtype_mk (fun x => hfr x.property)))
    convert h using 1
    funext x
    exact aCY x
  obtain ⟨n, P, _, hP, hPr⟩ := hd.bIv
  let J := P.aSn hP
  have hJ := P.bew hP
  have hJr : J.space = r := (P.a69 hP).trans hPr
  have hk : fF k r := by
    rw [← hJr]
    exact hg.a4T he hgi J hJ (c9r.mono hJr.subset)
      (fun _ hx => hkc (hJr.subset hx))
      ((hf.restrict_finite J hJ (hJr.subset.trans hd.1)).congr
        (fun x hx => (hvalue x (hJr.subset hx)).symm))
  have hki : InjOn k r := by
    intro x hx y hy hxy
    apply hfi (hd.1 hx) (hd.1 hy)
    rw [← hvalue x hx, ← hvalue y hy, hxy]
  have aMM : k '' r = q := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := lW.subset ⟨x, hx, rfl⟩
      exact hgi (hc.1 hy) (hkc hx) (hyx.trans (hvalue x hx).symm) ▸ hy
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := lW.symm.subset ⟨y, hy, rfl⟩
      exact ⟨x, hx, hgi (hkc hx) (hc.1 hy) ((hvalue x hx).trans hxy)⟩
  obtain ⟨H, hH, anh⟩ := hk.akI hki
  refine ⟨H.trans (Homeomorph.setCongr aMM), hH.setCongr rfl aMM, ?_⟩
  intro x
  change f x = g (H x)
  rw [anh x, hvalue x x.property]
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
theorem acpL
    {X : Type*} {F : Set X} {f g : P2 → X}
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (aZ8 : ∀ x ∈ Ann, f x ∈ F ↔ x ∈ Q₀)
    (a5U : ∀ x ∈ Ann, g x ∈ F ↔ x ∈ Q₀)
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F = {p}) :
    ∃ a b : P2, a ∈ Q₀ ∧ b ∈ Q₀ ∧ f a = p ∧ g b = p ∧
      (Ann ∩ f ⁻¹' (g '' Ann)) ∩ Q₀ = {a} ∧
      (Ann ∩ g ⁻¹' (f '' Ann)) ∩ Q₀ = {b} := by
  have hp := hpoint.symm.subset (mem_singleton p)
  obtain ⟨a,ha,hap⟩ := hp.1.1
  obtain ⟨b,hb,hbp⟩ := hp.1.2
  have haQ := (aZ8 a ha).mp (hap.symm ▸ hp.2)
  have hbQ := (a5U b hb).mp (hbp.symm ▸ hp.2)
  refine ⟨a,b,haQ,hbQ,hap,hbp,?_,?_⟩
  · apply Subset.antisymm
    · intro x hx
      have hxp : f x = p := hpoint.subset
        ⟨⟨⟨x,hx.1.1,rfl⟩,hx.1.2⟩,(aZ8 x hx.1.1).mpr hx.2⟩
      exact hfi hx.1.1 ha (hxp.trans hap.symm)
    · rintro x rfl
      exact ⟨⟨ha,⟨b,hb,hbp.trans hap.symm⟩⟩,haQ⟩
  · apply Subset.antisymm
    · intro x hx
      have hxp : g x = p := hpoint.subset
        ⟨⟨hx.1.2,⟨x,hx.1.1,rfl⟩⟩,(a5U x hx.1.1).mpr hx.2⟩
      exact hgi hx.1.1 hb (hxp.trans hbp.symm)
    · rintro x rfl
      exact ⟨⟨hb,⟨a,ha,hap.trans hbp.symm⟩⟩,hbQ⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.actF
    {E V X Z ι : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qe ℝ V]
    [Qb X] [Qb Z] {e : ι → Qa X V}
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X} {Q : Set Z}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qd p × Qd p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (f : Bool → Z → X) (q : Bool → Q ≃ₜ Qd p)
    (hf : ∀ b (z : Q), f b z =
      (h (if b then (((p / 2 : ℝ) : Qd p), q b z)
        else (q b z, ((p / 2 : ℝ) : Qd p))) : X)) :
    ∀ x ∈ f false '' Q ∩ f true '' Q,
      ∃ d : ℝ, 0 < d ∧ ∃ u : P2 → X,
        e5 e u (Icc (-d) d ×ˢ Icc (-d) d) ∧
        InjOn u (Icc (-d) d ×ˢ Icc (-d) d) ∧
        MapsTo u (Icc (-d) d ×ˢ Icc (-d) d) S ∧ u 0 = x ∧
        (∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d, u z ∈ f false '' Q ↔ z.2 = 0) ∧
        ∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d, u z ∈ f true '' Q ↔ z.1 = 0 := by
  have hp : 0 < p := Fact.out
  let k (b : Bool) (t : Qd p) : X :=
    h (if b then (((p / 2 : ℝ) : Qd p), t)
      else (t, ((p / 2 : ℝ) : Qd p)))
  have himage (b : Bool) : f b '' Q = range (k b) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨q b ⟨z, hz⟩, (hf b ⟨z, hz⟩).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨z, hz⟩ := (q b).surjective t
      exact ⟨z, z.property, (hf b z).trans (congrArg (k b) hz)⟩
  intro x hx
  have jx0 (b : Bool) : range (fun z : Q => f b z) = f b '' Q := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have mD := (ruK h q ((p / 2 : ℝ) : Qd p)
    (fun b z => f b z) (hf false) (hf true)).1
  rw [jx0 false, jx0 true] at mD
  have cm1 := mem_singleton_iff.mp (mD.subset hx)
  obtain ⟨u, hu, hui, huS, hu0, _, dHQ, b45⟩ :=
    M.acuw H F hF aos h hvalue
  rw [neg_div] at hu hui huS dHQ b45
  refine ⟨p / 4, by positivity, u, hu, hui, huS, hu0.trans cm1.symm, ?_, ?_⟩
  · intro z hz
    rw [himage false]
    exact dHQ z hz
  · intro z hz
    rw [himage true]
    exact b45 z hz
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "V3" => (Fin 3 → ℝ)
theorem aGT.acuo
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ z : K.space, F z = (H z : X))
    (h : (Qd p × Qd p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z)) :
    ∃ v : ℝ × ℝ → X, e5 e v (aMN p) ∧
      ∀ z : Square p, v (z.1, z.2) = (h (projection p z) : X) := by
  obtain ⟨U, hU, hUv⟩ := M.d0s
  have hmap : MapsTo U (aMN p) K.space := by
    intro z hz
    let z' : Square p := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    have hh := hUv z'
    change U z = (M.map z' : E) at hh
    rw [hh]
    exact (M.map z').property
  have hp : 0 < p := Fact.out
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ :=
    (aa2 hp).prod (aa2 hp)
  have hv : e5 e (F ∘ U) L.space :=
    hF.afH L hL (hLs.symm ▸ hU) (hLs.symm ▸ hmap)
  refine ⟨F ∘ U, ?_, ?_⟩
  · simpa only [hLs, aMN] using hv
  intro z
  change F (U (z.1, z.2)) = (h (projection p z) : X)
  rw [hUv, aos, ← hvalue]
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.actI
    {E : Type*} [Qc E] [Qe ℝ E]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K) (h : (Qd p × Qd p) ≃ₜ K.space)
    (hh : ∀ z : Square p, h (projection p z) = M.map z)
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) :
    fF
      (fun z : P2 => (h ((z.1 : Qd p), (z.2 : Qd p)) : E)) J.space := by
  classical
  have hp : 0 < p := Fact.out
  obtain ⟨u, hu, huv⟩ := M.d0s
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (J.adC hJ).isBounded
  let I : Set ℤ := Icc ⌊-B / p⌋ ⌊B / p⌋
  let σ := I × I
  let shift (n : σ) : P2 := ((n.1 : ℤ) * p, (n.2 : ℤ) * p)
  let tr (n : σ) : P2 ≃ᴬ[ℝ] P2 := ContinuousAffineEquiv.constVAdd ℝ P2 (-shift n)
  let T (n : σ) : Set P2 := (tr n).symm '' aMN p
  have p8 (n : ℤ) (x : ℝ) : ((x - n * p : ℝ) : Qd p) = (x : Qd p) := by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  have aqP (n : σ) : fF
      (fun z : P2 => (h ((z.1 : Qd p), (z.2 : Qd p)) : E)) (T n) := by
    apply (hu.b72 (tr n)).congr
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    have htx : tr n ((tr n).symm x) = x := (tr n).apply_symm_apply x
    change u (tr n ((tr n).symm x)) = _
    rw [htx, huv (⟨x.1, hx.1⟩, ⟨x.2, hx.2⟩), ← hh]
    change (h ((x.1 : AddCircle p), (x.2 : AddCircle p)) : E) = _
    have aae : (tr n).symm x = (x.1 + (n.1 : ℤ) * p, x.2 + (n.2 : ℤ) * p) := by
      change -(-shift n) + x = _
      rw [neg_neg]
      ext <;> dsimp [shift] <;> ring
    rw [aae]
    apply congrArg (fun z => (h z : E))
    apply Prod.ext
    · have hp' := p8 (n.1 : ℤ) (x.1 + (n.1 : ℤ) * p)
      simpa only [add_sub_cancel_right] using hp'
    · have hp' := p8 (n.2 : ℤ) (x.2 + (n.2 : ℤ) * p)
      simpa only [add_sub_cancel_right] using hp'
  have hcover : J.space ⊆ ⋃ n : σ, T n := by
    intro z hz
    have hnorm := hB z hz
    have hx : -B ≤ z.1 ∧ z.1 ≤ B := abs_le.mp
      ((show |z.1| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using norm_fst_le z).trans hnorm)
    have hy : -B ≤ z.2 ∧ z.2 ≤ B := abs_le.mp
      ((show |z.2| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using norm_snd_le z).trans hnorm)
    have hn {x : ℝ} (hx : -B ≤ x ∧ x ≤ B) : ⌊x / p⌋ ∈ I :=
      ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hp).mpr hx.1),
        Int.floor_mono ((div_le_div_iff_of_pos_right hp).mpr hx.2)⟩
    let n : σ := (⟨⌊z.1 / p⌋, hn hx⟩, ⟨⌊z.2 / p⌋, hn hy⟩)
    have rAy (x : ℝ) : x - ⌊x / p⌋ * p ∈ Icc (0 : ℝ) p := by
      have hl := (le_div_iff₀ hp).mp (Int.floor_le (x / p))
      have hu := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
      constructor <;> linarith
    have htz : tr n z ∈ aMN p := by
      change (-( ((⌊z.1 / p⌋ : ℤ) : ℝ) * p) + z.1 ∈ Icc (0 : ℝ) p) ∧
        (-( ((⌊z.2 / p⌋ : ℤ) : ℝ) * p) + z.2 ∈ Icc (0 : ℝ) p)
      constructor
      · convert rAy z.1 using 1; ring
      · convert rAy z.2 using 1; ring
    exact mem_iUnion.mpr ⟨n, tr n z, htz, (tr n).symm_apply_apply z⟩
  exact (fF.iUnion aqP).restrict J hJ hcover
theorem aGT.actJ
    {E Z : Type*} [Qc E] [Qe ℝ E]
    [Qc Z] [Qe ℝ Z]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K) (h : (Qd p × Qd p) ≃ₜ K.space)
    (hh : ∀ z : Square p, h (projection p z) = M.map z)
    {A : Set Z} {r : Z → P2} (hr : fF r A) :
    fF
      (fun z : Z => (h (((r z).1 : Qd p), ((r z).2 : Qd p)) : E)) A := by
  obtain ⟨J, hJ, hJs⟩ := hr.a9z
  exact (M.actI h hh J hJ).comp hr
    (fun x hx => hJs.symm.subset ⟨x, hx, rfl⟩)
theorem aGT.nfq
    {E Z V X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E]
    [Qc Z] [Qe ℝ Z] [FiniteDimensional ℝ Z]
    [Qc V] [Qe ℝ V] [Qb X]
    {e : ι → Qa X V}
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qd p × Qd p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (J : SimplicialComplex ℝ Z) (hJ : J.faces.Finite)
    {r : Z → P2} (hr : fF r J.space) :
    e5 e
      (fun z : Z => (h (((r z).1 : Qd p), ((r z).2 : Qd p)) : X)) J.space := by
  let k := h.trans H.symm
  have hk (z : Square p) : k (projection p z) = M.map z := by
    change H.symm (h (projection p z)) = M.map z
    rw [hvalue, H.symm_apply_apply]
  have hm := M.actJ k hk hr
  have hcomp := hF.afH J hJ hm (fun z _ => (k _).property)
  apply hcomp.congr
  intro z _
  change F (k _) = _
  rw [aos]
  exact congrArg Subtype.val (H.apply_symm_apply _)
end PoincareMT.aY.aqa
end
section
open Set
namespace PoincareMT.aY
theorem acrA
    {X : Type*} [Qb X] (F : X ≃ₜ X)
    {R C : Set X} {a : X} (hR : F ⁻¹' R = R)
    (ha : a ∈ frontier R) (hC : connectedComponentIn (frontier R) a = C)
    (hfix : F a = a) : F ⁻¹' C = C := by
  have cW : F ⁻¹' frontier R = frontier R := by rw [F.preimage_frontier, hR]
  have himage : F '' frontier R = frontier R := by
    calc
      F '' frontier R = F '' (F ⁻¹' frontier R) := congrArg (Set.image F) cW.symm
      _ = frontier R := F.image_preimage _
  have hFC : F '' C = C := by
    rw [← hC, F.image_connectedComponentIn ha, himage, hfix]
  calc
    F ⁻¹' C = F ⁻¹' (F '' C) := congrArg (Set.preimage F) hFC.symm
    _ = C := F.preimage_image _
theorem acrC
    {E X : Type*} [Qb X]
    {A rim : Set E} {R C : Set X} {f k : E → X}
    (H : X ≃ₜ X) (hC : C ⊆ frontier R) (hHC : H ⁻¹' C = C)
    (hfp : ∀ x ∈ A, f x ∈ frontier R ↔ x ∈ rim)
    (hkp : ∀ x ∈ A, k x ∈ frontier R ↔ x ∈ rim)
    (lW : EqOn k (H ∘ f) (A ∩ rim)) :
    ∀ x ∈ A, k x ∈ C ↔ f x ∈ C := by
  intro x hx
  constructor
  · intro hkC
    have hxr := (hkp x hx).mp (hC hkC)
    rw [lW ⟨hx, hxr⟩] at hkC
    exact hHC.subset hkC
  · intro hfC
    have hxr := (hfp x hx).mp (hC hfC)
    rw [lW ⟨hx, hxr⟩]
    exact hHC.symm.subset hfC
theorem acrF
    {E X : Type*} [Qb X]
    {A rim : Set E} {R T C : Set X} {f k : E → X}
    (H : X ≃ₜ X)
    (hC : C ⊆ frontier R) (hHC : H ⁻¹' C = C) (hHT : H ⁻¹' T = T)
    (hfp : ∀ x ∈ A, f x ∈ frontier R ↔ x ∈ rim)
    (hkp : ∀ x ∈ A, k x ∈ frontier R ↔ x ∈ rim)
    (lW : EqOn k (H ∘ f) (A ∩ rim)) :
    ((k '' A) ∩ T) ∩ C = H '' (((f '' A) ∩ T) ∩ C) := by
  ext y
  constructor
  · rintro ⟨⟨⟨x, hx, rfl⟩, hxT⟩, hxC⟩
    have hxr := (hkp x hx).mp (hC hxC)
    have heq := lW ⟨hx, hxr⟩
    rw [heq] at hxT hxC
    exact ⟨f x, ⟨⟨mem_image_of_mem f hx, hHT.subset hxT⟩,
      hHC.subset hxC⟩, heq.symm⟩
  · rintro ⟨y, ⟨⟨⟨x, hx, rfl⟩, hxT⟩, hxC⟩, rfl⟩
    have hxr := (hfp x hx).mp (hC hxC)
    exact ⟨⟨⟨x, hx, lW ⟨hx, hxr⟩⟩, hHT.symm.subset hxT⟩, hHC.symm.subset hxC⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "E" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acsN
    {D X ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {S T : Set X} {b : Bool}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {g : D → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (x : K.space) (C : aes e S T (g x) b)
    {U : Set X} (hU : IsOpen U) (hxU : g x ∈ U) :
    let Q := C.chart.trans C.coordinates
    ∃ (r : ℝ) (J : SimplicialComplex ℝ D) (O A W : Set X),
      0 < r ∧ J.faces.Finite ∧ J.aqi K ∧
      IsOpen O ∧ g x ∈ O ∧ O ⊆ U ∩ Q.source ∧
      IsCompact A ∧ A ⊆ O ∧ IsOpen W ∧ g x ∈ W ∧ W ⊆ O ∧
      A = Q.symm '' closedBall (0 : E) r ∧ W = O ∩ {y | ‖(Q y).1‖ < r} ∧
      ∀ (N : SimplicialComplex ℝ D), N.faces.Finite → N.aqi J →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∃ (c : ℝ) (F : X ≃ₜ X), c ∈ Ioo (0 : ℝ) epsilon ∧
        EqOn F id Aᶜ ∧
        (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3) ∧
        F ⁻¹' T = T ∧
        (∀ z ∈ Q.target, Q.symm z ∈ F '' S ↔
          (bh9.d0I r c z).2 = 0 ∧ (b = true → 0 ≤ z.1.2)) ∧
        (∀ s ∈ N.faces, MapsTo g (convexHull ℝ (s : Set D)) O →
          ∃ B : D →ᴬ[ℝ] E,
            EqOn ((bh9.d0I r c) ∘ Q ∘ g) B
              (convexHull ℝ (s : Set D))) ∧
        Disjoint (F '' S) (g '' N.vertices ∩ W) ∧
        ((F '' S) \ S) ⊆ W ∧
        ∀ (R : Set X) (B : Set (ℝ × ℝ)),
          (∀ z ∈ C.coordinates.source,
            C.chart.symm z ∈ R ↔ (C.coordinates z).1 ∈ B) → F ⁻¹' R = R := by
  let Q := C.chart.trans C.coordinates
  have hxQ : g x ∈ Q.source := ⟨C.a3y, C.bnt⟩
  have hQx : Q (g x) = 0 := C.center_zero
  have akn (i : ι) : k7 ((e i).symm.trans Q)
      ((e i).symm.trans Q).source := by
    have h := ((aTW V3 _).mp (C.compatible i)).1
    simpa only [Q, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.trans_source, preimage_inter, preimage_comp, inter_assoc,
      Function.comp_assoc] using C.bwO.comp h
  obtain ⟨f, O, hf, hO, xQ, hOU, hfg⟩ :=
    bh9.acs2 K hK hg hgi Q akn x hxQ hU hxU
  have bPz : (0 : E) ∈ Q.target := hQx ▸ Q.map_source hxQ
  have hQzero : Q.symm 0 = g x := by rw [← hQx, Q.left_inv hxQ]
  let V : Set E := Q.target ∩ Q.symm ⁻¹' O
  have hV : IsOpen V := Q.symm.isOpen_inter_preimage hO
  have aNU : (0 : E) ∈ V := ⟨bPz, by change Q.symm 0 ∈ O; rw [hQzero]; exact xQ⟩
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 aNU
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have bXd : closedBall (0 : E) r ⊆ V := by
    intro z hz
    exact hεV ((mem_closedBall.mp hz).trans_lt (half_lt_self hε))
  have eEO := bXd.trans inter_subset_left
  obtain ⟨J, hJ, hJK, acg⟩ :=
    bh9.actp K hK hf r
  let A := Q.symm '' closedBall (0 : E) r
  let W := O ∩ {y | ‖(Q y).1‖ < r}
  have hWO : W ⊆ O := inter_subset_left
  have hW : IsOpen W :=
    ((continuous_fst.comp_continuousOn (Q.continuousOn.mono (hOU.trans inter_subset_right))).norm).isOpen_inter_preimage hO isOpen_Iio
  have hxW : g x ∈ W := ⟨xQ, by change ‖(Q (g x)).1‖ < r; rw [hQx]; simpa using hr⟩
  refine ⟨r, J, O, A, W, hr, hJ, hJK, hO, xQ, hOU,
    (isCompact_closedBall _ _).image_of_continuousOn (Q.symm.continuousOn.mono eEO),
    ?_, hW, hxW,
    hWO, rfl, rfl, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (bXd hz).2
  · intro N hN hNJ epsilon hepsilon
    have hNK : N.space = K.space := hNJ.aaN.trans hJK.aaN
    obtain ⟨c, H, hc, apQ, hval, hoff, _, _, q7, aeu⟩ :=
      acg N hN hNJ epsilon hepsilon
    obtain ⟨F, _, bQx, akw, auc, hFT, hS, hmarks⟩ :=
      C.acti he H apQ hval hoff eEO
    refine ⟨c, F, hc, bQx, akw, auc, hFT, hS, ?_, ?_, ?_, hmarks⟩
    · intro s hs hmap
      obtain ⟨B, hB⟩ := q7 s hs
      refine ⟨B, ?_⟩
      intro z hz
      have heq := hfg z (hNK.subset (N.convexHull_subset_space hs hz)) (hmap hz)
      change bh9.d0I r c (Q (g z)) = B z
      rw [← heq]
      exact hB hz
    · apply disjoint_left.mpr
      rintro v hvS ⟨⟨z, hz, rfl⟩, hzW⟩
      have hzO := hWO hzW
      have hzQ := (hOU hzO).2
      have hfz := hfg z (hNK.subset (N.vertices_subset_space hz)) hzO
      have hvz := (hS (Q (g z)) (Q.map_source hzQ)).mp
        (by change Q.symm (Q (g z)) ∈ F '' S; rwa [Q.left_inv hzQ])
      have adH : f z ∈ H '' {p : E | p.2 = 0} := by
        rw [hfz]
        exact (bh9.nfm hval _).mpr hvz.1
      have hnorm : ‖(f z).1‖ < r := by
        rw [hfz]
        exact hzW.2
      exact disjoint_left.mp aeu adH ⟨⟨z, hz, rfl⟩, hnorm⟩
    · rintro v ⟨hvS, d5x⟩
      have hvA : v ∈ A := by
        by_contra hn
        obtain ⟨w, hw, hwv⟩ := hvS
        exact d5x (F.injective (hwv.trans (bQx hn).symm) ▸ hw)
      obtain ⟨z, hz, rfl⟩ := hvA
      have hzQ := eEO hz
      have hnew := (hS z hzQ).mp hvS
      have adH : z ∈ H '' {p : E | p.2 = 0} :=
        (bh9.nfm hval _).mpr hnew.1
      have bi6 : z ∉ {p : E | p.2 = 0} := by
        intro hz0
        change z.2 = 0 at hz0
        apply d5x
        have hzC : z ∈ C.coordinates.target := hzQ.1
        change C.chart.symm (C.coordinates.symm z) ∈ S
        apply (C.bnu _ (C.coordinates.map_target hzC)).mpr
        simpa only [C.coordinates.right_inv hzC] using And.intro hz0 hnew.2
      refine ⟨(bXd hz).2, ?_⟩
      change ‖(Q (Q.symm z)).1‖ < r
      rw [Q.right_inv hzQ]
      exact bh9.acs5 hval ⟨adH, bi6⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem actd
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X ≃ₜ X) (B : Qa X V3)
    (hF : ∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3) :
    ∀ i, (e i).symm.trans (F.toOpenPartialHomeomorph.trans B) ∈
      jz V3 := by
  intro i
  let D := (e i).symm.trans (F.toOpenPartialHomeomorph.trans B)
  apply (amL D).mpr
  apply k7.locality
  intro x hx
  obtain ⟨j, hj⟩ := hcover (F ((e i).symm x))
  let A := (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j))
  let C := (e j).symm.trans B
  have hxA : x ∈ A.source := ⟨hx.1, mem_univ _, hj⟩
  have hcomp := ((amL C).mp (hB j)).comp
    ((amL A).mp (hF i j))
  refine ⟨A.source, hxA, ?_⟩
  have hsub : D.source ∩ A.source ⊆ A.source ∩ A ⁻¹' C.source := by
    intro y hy
    have hyj : F ((e i).symm y) ∈ (e j).source := hy.2.2.2
    refine ⟨hy.2, (e j).map_source hyj, ?_⟩
    change (e j).symm ((e j) (F ((e i).symm y))) ∈ B.source
    rw [(e j).left_inv hyj]
    exact hy.1.2.2
  apply (hcomp.mono (D.open_source.inter A.open_source) hsub).congr
  intro y hy
  have hyj : F ((e i).symm y) ∈ (e j).source := hy.2.2.2
  change B ((e j).symm ((e j) (F ((e i).symm y)))) = B (F ((e i).symm y))
  rw [(e j).left_inv hyj]
def aes.nfj
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S T : Set X} {y : X} {b : Bool}
    (C : aes e S T y b)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X ≃ₜ X)
    (auc : ∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hT : F ⁻¹' T = T) :
    aes e (F '' S) T (F y) b where
  chart := F.symm.toOpenPartialHomeomorph.trans C.chart
  coordinates := C.coordinates
  compatible := actd e hcover F.symm C.chart
    auc C.compatible
  a3y := ⟨mem_univ _, by simpa using C.a3y⟩
  bnt := by simpa using C.bnt
  center_zero := by simpa using C.center_zero
  ayI := fun z hz => ⟨C.ayI hz, mem_univ _⟩
  bwO := C.bwO
  bQR := C.bQR
  bnu := by
    intro z hz
    change F (C.chart.symm z) ∈ F '' S ↔ _
    rw [F.injective.mem_set_image]
    exact C.bnu z hz
  bpz := by
    intro z hz
    change F (C.chart.symm z) ∈ T ↔ _
    have hmem : F (C.chart.symm z) ∈ T ↔ C.chart.symm z ∈ T := by
      change C.chart.symm z ∈ F ⁻¹' T ↔ _
      rw [hT]
    exact hmem.trans (C.bpz z hz)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
  {e : ι → Qa X V3} {R : Set X}
theorem j3.rqk (he : j3 e R)
    (hR : Qg R) (biN : Qg (interior R)ᶜ) :
    ∃ r : X → ℝ, Qf r ∧
      (∀ i, k7 (r ∘ (e i).symm) (e i).target) ∧
      ∀ x, (x ∈ R ↔ 0 ≤ r x) ∧ (x ∈ frontier R ↔ r x = 0) ∧
        (x ∈ interior R ↔ 0 < r x) ∧ (x ∉ R ↔ r x < 0) := by
  obtain ⟨a, U, _, hRU, hac, ha, _, eaM, hazero, hapos⟩ :=
    OpenPartialHomeomorph.klA
      e he.compatible he.cover hR (Subset.rfl : R ⊆ R) he.halfspace
  obtain ⟨b, V, _, acGu, hbc, hb, _, bl4, aDA, hbpos⟩ :=
    OpenPartialHomeomorph.klA
      e he.compatible he.cover biN (Subset.rfl : (interior R)ᶜ ⊆ (interior R)ᶜ)
      he.dHL.halfspace
  let r := fun x => a x - b x
  have hrpos (x : X) (hx : x ∈ interior R) : 0 < r x := by
    have hp := (hapos x (hRU (interior_subset hx))).2.2.mp hx
    have hn := bl4 x (show x ∉ (interior R)ᶜ from fun h => h hx)
    dsimp only [r]
    linarith
  have fl8 (x : X) (hx : x ∉ R) : r x < 0 := by
    have nim : x ∈ (interior R)ᶜ := fun h => hx (interior_subset h)
    have aga : x ∈ interior (interior R)ᶜ := by
      rw [interior_compl, he.aJn]
      exact hx
    have hp := (hbpos x (acGu nim)).2.2.mp aga
    have hn := eaM x hx
    dsimp only [r]
    linarith
  have bBO (x : X) (hx : x ∈ frontier R) : r x = 0 := by
    have nim : x ∈ frontier (interior R)ᶜ := he.cLC.symm ▸ hx
    simp only [r, hazero x hx, aDA x nim, sub_self]
  refine ⟨r, hac.sub hbc, fun i => ?_, ?_⟩
  · exact ((ha i).add (hb i).neg).congr (fun _ _ => (sub_eq_add_neg _ _).symm)
  · intro x
    by_cases hx : x ∈ R
    · by_cases hi : x ∈ interior R
      · have hp := hrpos x hi
        have hnf : x ∉ frontier R := fun hf =>
          disjoint_left.mp disjoint_interior_frontier hi hf
        exact ⟨iff_of_true hx hp.le, iff_of_false hnf hp.ne',
          iff_of_true hi hp, iff_of_false (not_not.mpr hx) (not_lt_of_ge hp.le)⟩
      · have hf : x ∈ frontier R := (mem_frontier_iff_notMem_interior hx).mpr hi
        rw [bBO x hf]
        exact ⟨iff_of_true hx le_rfl, iff_of_true hf rfl,
          iff_of_false hi (lt_irrefl _), iff_of_false (not_not.mpr hx) (lt_irrefl _)⟩
    · have hn := fl8 x hx
      have hnf : x ∉ frontier R := fun hf => hx (he.closed.frontier_subset hf)
      have hni : x ∉ interior R := fun hi => hx (interior_subset hi)
      exact ⟨iff_of_false hx (not_le_of_gt hn), iff_of_false hnf hn.ne,
        iff_of_false hni (not_lt_of_ge hn.le), iff_of_true hx hn⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.ash
open aqa
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
def rDl (q : Set E) (a b c d : E) : Prop :=
  ∃ A B C D : Set E,
    c8 ℝ A {a, b} ∧ c8 ℝ B {b, c} ∧
    c8 ℝ C {c, d} ∧ c8 ℝ D {d, a} ∧
    (A ∪ B) ∪ (C ∪ D) = q ∧
    A ∩ B = {b} ∧ B ∩ C = {c} ∧ C ∩ D = {d} ∧ D ∩ A = {a} ∧
    Disjoint A C ∧ Disjoint B D
private theorem acC1
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    {a b c : E} (ha : a ∈ q) (hb : b ∈ q) (hc : c ∈ q)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ A B C : Set E,
      c8 ℝ A {a, b} ∧ c8 ℝ B {b, c} ∧
      c8 ℝ C {c, a} ∧ (A ∪ B) ∪ C = q ∧
      A ∩ B = {b} ∧ B ∩ C = {c} ∧ C ∩ A = {a} := by
  obtain ⟨U, V, hU, hV, huv, hiv⟩ := hd.b3g ha hc hac
  have hbuv : b ∈ U ∪ V := huv.symm ▸ hb
  have oriented : ∃ U V : Set E,
      c8 ℝ U {a, c} ∧ c8 ℝ V {a, c} ∧
      U ∪ V = q ∧ U ∩ V = {a, c} ∧ b ∈ U := by
    rcases hbuv with hbU | hbV
    · exact ⟨U, V, hU, hV, huv, hiv, hbU⟩
    · exact ⟨V, U, hV, hU, by rw [union_comm]; exact huv,
        by rw [inter_comm]; exact hiv, hbV⟩
  obtain ⟨U, V, hU, hV, huv, hiv, hbU⟩ := oriented
  obtain ⟨A, B, hA, hB, iuv, jop, hcA, haB⟩ :=
    rCP hU hbU hac hab hbc
  have hAU : A ⊆ U := by rw [← iuv]; exact subset_union_left
  have hBU : B ⊆ U := by rw [← iuv]; exact subset_union_right
  have cross {x : E} (hxU : x ∈ U) (hxV : x ∈ V) : x = a ∨ x = c := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hiv.subset ⟨hxU, hxV⟩
  refine ⟨A, B, V, hA, hB, by simpa only [pair_comm c a] using hV,
    by rw [iuv, huv], jop, ?_, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      rcases cross (hBU hx.1) hx.2 with rfl | rfl
      · exact (haB hx.1).elim
      · simp
    · rintro x rfl
      exact ⟨hB.1 (by simp), hV.1 (by simp)⟩
  · apply Subset.antisymm
    · intro x hx
      rcases cross (hAU hx.2) hx.1 with rfl | rfl
      · simp
      · exact (hcA hx.2).elim
    · rintro x rfl
      exact ⟨hV.1 (by simp), hA.1 (by simp)⟩
private theorem nht
    {q A B C : Set E} {a b c d : E}
    (hA : c8 ℝ A {a, b}) (hB : c8 ℝ B {b, c})
    (hC : c8 ℝ C {c, a})
    (hcover : (A ∪ B) ∪ C = q) (hAB : A ∩ B = {b})
    (hBC : B ∩ C = {c}) (hCA : C ∩ A = {a})
    (hd : d ∈ A) (hab : a ≠ b) (had : a ≠ d) (hdb : d ≠ b) :
    rDl q a d b c := by
  obtain ⟨U, V, hU, hV, huv, hiv, hbU, haV⟩ :=
    rCP hA hd hab had hdb
  have hUA : U ⊆ A := by rw [← huv]; exact subset_union_left
  have hVA : V ⊆ A := by rw [← huv]; exact subset_union_right
  refine ⟨U, V, B, C, hU, hV, hB, hC, ?_, hiv, ?_, hBC, ?_, ?_, ?_⟩
  · rw [huv, ← union_assoc, hcover]
  · apply Subset.antisymm
    · exact fun x hx ↦ hAB.subset ⟨hVA hx.1, hx.2⟩
    · rintro x rfl
      exact ⟨hV.1 (by simp), hB.1 (by simp)⟩
  · apply Subset.antisymm
    · exact fun x hx ↦ hCA.subset ⟨hx.1, hUA hx.2⟩
    · rintro x rfl
      exact ⟨hC.1 (by simp), hU.1 (by simp)⟩
  · apply disjoint_left.mpr
    intro x hxU hxB
    have heq : x = b := hAB.subset ⟨hUA hxU, hxB⟩
    exact hbU (heq ▸ hxU)
  · apply disjoint_left.mpr
    intro x hxV hxC
    have heq : x = a := hCA.subset ⟨hxC, hVA hxV⟩
    exact haV (heq ▸ hxV)
theorem acC3
    {d q : Set E} (hd : c8 (ℝ × ℝ) d q)
    (marks : Fin 4 → E) (hm : Function.Injective marks) (hq : ∀ i, marks i ∈ q) :
    ∃ σ : Fin 4 ≃ Fin 4,
      rDl q (marks (σ 0)) (marks (σ 1)) (marks (σ 2)) (marks (σ 3)) := by
  have hne {i j : Fin 4} (h : i ≠ j) : marks i ≠ marks j := fun he ↦ h (hm he)
  obtain ⟨A, B, C, hA, hB, hC, hcover, hAB, hBC, hCA⟩ :=
    acC1 hd (hq 0) (hq 2) (hq 1)
      (hne (by decide)) (hne (by decide)) (hne (by decide))
  have aGy : marks 3 ∈ (A ∪ B) ∪ C := hcover.symm ▸ hq 3
  rcases aGy with (h3 | h3) | h3
  · let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![0, 3, 2, 1] (by decide)
    refine ⟨σ, ?_⟩
    exact nht hA hB hC hcover hAB hBC hCA h3
      (hne (by decide)) (hne (by decide)) (hne (by decide))
  · let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![2, 3, 1, 0] (by decide)
    refine ⟨σ, ?_⟩
    have hc : (B ∪ C) ∪ A = q := by
      calc
        (B ∪ C) ∪ A = (A ∪ B) ∪ C := by ext x; simp only [mem_union]; tauto
        _ = q := hcover
    exact nht hB hC hA hc hBC hCA hAB h3
      (hne (by decide)) (hne (by decide)) (hne (by decide))
  · let σ : Fin 4 ≃ Fin 4 := Equiv.ofBijective ![1, 3, 0, 2] (by decide)
    refine ⟨σ, ?_⟩
    have hc : (C ∪ A) ∪ B = q := by
      calc
        (C ∪ A) ∪ B = (A ∪ B) ∪ C := by ext x; simp only [mem_union]; tauto
        _ = q := hcover
    exact nht hC hA hB hc hCA hAB hBC h3
      (hne (by decide)) (hne (by decide)) (hne (by decide))
end PoincareMT.aY.ash
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  [Fintype K.aaB.faces]
noncomputable def cNa
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) : Set E :=
  (K.aaB.m6 {(aRC K e).val}).space
noncomputable def cdD
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) : Set E :=
  (K.aaB.aaB.link (aRC K e).val).space
noncomputable def bVo
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) (t : Finset E) : Set E :=
  (K.aaB.m6
    {(aRC K e).val, t.centroid ℝ id}).space
theorem acCo
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
    c8 (ℝ × ℝ) (cNa K e) (cdD K e) := by
  have cjc : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hc⟩ := hpure s hs
    exact ⟨t, ht, hc, hst⟩
  have hbound : ∀ s ∈ K.faces, s.card ≤ 3 := by
    intro s hs
    obtain ⟨t, _, hst, hc⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq hc
  exact K.aaB.iQv
    (K.eCS cjc)
    (K.fuY hbound k9)
    (aRC K e).property
    (K.khN cjc
      (fun p hp ↦ by simpa only [K.aYo] using abz p hp)
      (aRC K e).property)
omit [FiniteDimensional ℝ E] [Fintype K.aaB.faces] in
private theorem acCp
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b})
    {t u : Finset E}
    (k9 : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      ({a.val, b.val} : Finset E) ⊆ s} = {t, u})
    (q : E) (hq : q ≠ (aRC K e).val)
    (n8 : ({(aRC K e).val, q} : Finset E) ∈
      K.aaB.faces) :
    q = a.val ∨ q = b.val ∨ q = t.centroid ℝ id ∨ q = u.centroid ℝ id := by
  have hqv := K.aaB.ala n8
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  obtain ⟨s, hs, hsq⟩ := (K.cEE q).mp hqv
  have acCq : ({a.val, b.val} : Finset E) ∈ K.faces := by
    have hh := e.property.1
    change e.val.map (Function.Embedding.subtype _) ∈ K.faces at hh
    simpa only [heq, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using hh
  have aWL : (aRC K e).val =
      ({a.val, b.val} : Finset E).centroid ℝ id := by
    change (e.val.map (Function.Embedding.subtype _)).centroid ℝ id = _
    simp only [heq, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype]
  have hcard : ({a.val, b.val} : Finset E).card = 2 := by
    have hh := e.property.2
    simpa only [heq, Finset.card_map, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using
      (show (e.val.map (Function.Embedding.subtype _)).card = 2 by simpa using hh)
  have hne : s ≠ {a.val, b.val} := by
    intro h
    exact hq (by rw [← hsq, h, ← aWL])
  rw [aWL, ← hsq] at n8
  rcases (K.gVC ⟨_, acCq⟩ ⟨s, hs⟩).mp n8 with
    hsub | hsub
  · change ({a.val, b.val} : Finset E) ⊆ s at hsub
    have hcard' : s.card = 3 := by
      have hle := Finset.card_le_card hsub
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
      have hb := hbound s hs
      omega
    have hh := k9.subset ⟨hs, hcard', hsub⟩
    rcases hh with rfl | hh
    · exact Or.inr (Or.inr (Or.inl hsq.symm))
    · have hh' : s = u := hh
      exact Or.inr (Or.inr (Or.inr (by rw [← hh']; exact hsq.symm)))
  · change s ⊆ ({a.val, b.val} : Finset E) at hsub
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hpos := (K.nonempty_of_mem_faces hs).card_pos
    have hc : s.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    have hv := hsub (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have ekh : q = v := by simpa only [Finset.centroid_singleton, id_eq] using hsq.symm
    rcases hv with hv | hv
    · exact Or.inl (ekh.trans hv)
    · exact Or.inr (Or.inl (ekh.trans hv))
theorem fyU
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val) :
    cdC K e v ⊆ cdD K e := by
  have hadj := fyT K e v hv
  exact fun _ hx ↦ (K.aaB.fuC
    (cdB K v).property (aRC K e).property
    (fun h ↦ hadj.ne (Subtype.ext h)) hx).2
omit [FiniteDimensional ℝ E] [Fintype K.aaB.faces] in
theorem gZE
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3) :
    (aRC K e).val ≠ t.centroid ℝ id := by
  intro h
  have hh : (⟨e.val.map (Function.Embedding.subtype _), e.property.1⟩ : K.faces) = ⟨t, ht⟩ :=
    K.aGt h
  have hc := congrArg (fun s : K.faces ↦ s.val.card) hh
  change (e.val.map (Function.Embedding.subtype _)).card = t.card at hc
  rw [Finset.card_map, e.property.2, htc] at hc
  omega
theorem ks8
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3) :
    bVo K e t ⊆ cdD K e := by
  have htv : t.centroid ℝ id ∈ K.aaB.vertices :=
    (K.cEE _).mpr ⟨t, ht, rfl⟩
  exact fun _ hx ↦ (K.aaB.fuC
    (aRC K e).property htv
    (gZE K e ht htc) hx).1
theorem ngY
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b})
    {t u : Finset E}
    (k9 : {s : Finset E | s ∈ K.faces ∧ s.card = 3 ∧
      ({a.val, b.val} : Finset E) ⊆ s} = {t, u}) :
    cdD K e = cdC K e a ∪ cdC K e b ∪
      bVo K e t ∪ bVo K e u := by
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ ({a.val, b.val} : Finset E) ⊆ t :=
    k9.symm.subset (Or.inl rfl)
  have hu : u ∈ K.faces ∧ u.card = 3 ∧ ({a.val, b.val} : Finset E) ⊆ u :=
    k9.symm.subset (Or.inr rfl)
  apply Subset.antisymm
  · intro x hx
    rw [cdD,
      K.aaB.mP2
        (aRC K e).property] at hx
    obtain ⟨q, hq, hx⟩ := mem_iUnion₂.mp hx
    rcases acCp K hbound e heq k9 q hq.1 hq.2 with
      rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (by
        simpa only [cdC, dKt, Finset.pair_comm] using hx)))
    · exact Or.inl (Or.inl (Or.inr (by
        simpa only [cdC, dKt, Finset.pair_comm] using hx)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · exact union_subset
      (union_subset (union_subset
        (fyU K e a (by simp [heq]))
        (fyU K e b (by simp [heq])))
        (ks8 K e ht.1 ht.2.1))
      (ks8 K e hu.1 hu.2.1)
omit [FiniteDimensional ℝ E] [Fintype K.aaB.faces] in
private theorem acCr
    {v : E} {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hv : v ∈ s) (hst : s ⊆ t) :
    ({v, s.centroid ℝ id, t.centroid ℝ id} : Finset E) ∈
      K.aaB.faces := by
  apply (K.bD8 _).mpr
  refine ⟨{{v}, s, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
    · exact hs
    · exact ht
  · intro u hu w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    have hvs : ({v} : Finset E) ⊆ s := Finset.singleton_subset_iff.mpr hv
    have hvt := hvs.trans hst
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    all_goals first | exact Or.inl Subset.rfl | exact Or.inl hvs | exact Or.inr hvs |
      exact Or.inl hvt | exact Or.inr hvt | exact Or.inl hst | exact Or.inr hst
  · simp only [Finset.image_insert, Finset.image_singleton, Finset.centroid_singleton, id_eq]
noncomputable def dio
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (t : Finset E) : E :=
  ({v.val, (aRC K e).val, t.centroid ℝ id} : Finset E).centroid ℝ id
private theorem gZF
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {v : K.vertices} (hv : v ∈ e.val) {t : Finset E} (ht : t ∈ K.faces)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t) :
    ({v.val, (aRC K e).val, t.centroid ℝ id} : Finset E) ∈
      K.aaB.faces := by
  exact acCr K e.property.1 ht
    (Finset.mem_map.mpr ⟨v, hv, rfl⟩) het
omit [FiniteDimensional ℝ E] [DecidableEq E] [Fintype K.aaB.faces] in
private theorem gZG (v : K.vertices)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3) :
    v.val ≠ t.centroid ℝ id := by
  intro h
  have h' : ({v.val} : Finset E).centroid ℝ id = t.centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using h
  have hh : (⟨{v.val}, v.property⟩ : K.faces) = ⟨t, ht⟩ := K.aGt h'
  have hc := congrArg (fun s : K.faces ↦ s.val.card) hh
  change ({v.val} : Finset E).card = t.card at hc
  rw [Finset.card_singleton, htc] at hc
  omega
omit [Fintype K.aaB.faces] in
private theorem rC7
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {p q r w : E} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpw : p ≠ w) (hqw : q ≠ w) (hrw : r ≠ w)
    (hr : ({p, q, r} : Finset E) ∈ K.faces)
    (hw : ({p, q, w} : Finset E) ∈ K.faces) :
    c8 ℝ (K.m6 {p, q}).space
      {({p, q, r} : Finset E).centroid ℝ id, ({p, q, w} : Finset E).centroid ℝ id} := by
  have he : ({p, q} : Finset E) ∈ K.faces :=
    K.down_closed hr (by simp) (Finset.insert_nonempty _ _)
  have hrc : ({p, q, r} : Finset E).card = 3 := by simp [hpq, hpr, hqr]
  have hwc : ({p, q, w} : Finset E).card = 3 := by simp [hpq, hpw, hqw]
  have hne : ({p, q, r} : Finset E) ≠ {p, q, w} := by
    intro h
    have hh : r ∈ ({p, q, w} : Finset E) := h ▸ (by simp)
    simp [Ne.symm hpr, Ne.symm hqr, hrw] at hh
  have hsub : ({({p, q, r} : Finset E), {p, q, w}} : Set (Finset E)) ⊆
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ ({p, q} : Finset E) ⊆ t} := by
    rintro t (rfl | ht)
    · exact ⟨hr, hrc, by simp⟩
    · have ht' : t = {p, q, w} := ht
      subst t
      exact ⟨hw, hwc, by simp⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub (by
    rw [Set.ncard_pair hne, k9 _ he (Finset.card_pair hpq)]) (Set.toFinite _)
  exact (K.dgQ hbound he hr hw
    (Finset.card_pair hpq) hrc hwc (by simp) (by simp) hne
    (fun t ht hst hc ↦ heq.symm.subset ⟨ht, hc, hst⟩)).1
theorem rC8
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val)
    {t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htc : t.card = 3) (huc : u.card = 3) (htu : t ≠ u)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t)
    (heu : e.val.map (Function.Embedding.subtype _) ⊆ u) :
    c8 ℝ (cdC K e v)
      {dio K e v t, dio K e v u} := by
  have hve : v.val ≠ (aRC K e).val := by
    rw [← dKt K v]
    exact fun h ↦ (fyT K e v hv).ne (Subtype.ext h)
  have cL4 : t.centroid ℝ id ≠ u.centroid ℝ id := by
    intro h
    exact htu (congrArg Subtype.val
      (K.aGt h : (⟨t, ht⟩ : K.faces) = ⟨u, hu⟩))
  have h := rC7 K.aaB
    (K.ks9 (N := 2) hbound)
    (K.fuY hbound k9)
    hve (gZG K v ht htc)
    (gZE K e ht htc)
    (gZG K v hu huc)
    (gZE K e hu huc) cL4
    (gZF K e hv ht het) (gZF K e hv hu heu)
  simpa only [cdC, dKt, dio] using h
theorem ngZ
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (hab : a ≠ b) (heq : e.val = {a, b})
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t) :
    c8 ℝ (bVo K e t)
      {dio K e a t, dio K e b t} := by
  have hve (v : K.vertices) (hv : v ∈ e.val) :
      v.val ≠ (aRC K e).val := by
    rw [← dKt K v]
    exact fun h ↦ (fyT K e v hv).ne (Subtype.ext h)
  have hperm (v : E) :
      ({(aRC K e).val, t.centroid ℝ id, v} : Finset E) =
        {v, (aRC K e).val, t.centroid ℝ id} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have h := rC7 K.aaB
    (K.ks9 (N := 2) hbound)
    (K.fuY hbound k9)
    (gZE K e ht htc)
    (Ne.symm (hve a (by simp [heq]))) (Ne.symm (gZG K a ht htc))
    (Ne.symm (hve b (by simp [heq]))) (Ne.symm (gZG K b ht htc))
    (fun h ↦ hab (Subtype.ext h))
    (hperm a.val ▸ gZF K e (by simp [heq]) ht het)
    (hperm b.val ▸ gZF K e (by simp [heq]) ht het)
  simpa only [hperm, bVo, dio] using h
theorem i3g
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t) :
    cdC K e v ∩ bVo K e t = {dio K e v t} := by
  have hve : v.val ≠ (aRC K e).val := by
    rw [← dKt K v]
    exact fun h ↦ (fyT K e v hv).ne (Subtype.ext h)
  have hvt := gZG K v ht htc
  have eAR := gZE K e ht htc
  have hcard : ({v.val, (aRC K e).val, t.centroid ℝ id} : Finset E).card = 3 := by
    simp [hve, hvt, eAR]
  have n8 := gZF K e hv ht het
  rw [cdC, dKt, bVo,
    K.aaB.bYL]
  have hunion : ({v.val, (aRC K e).val} ∪
      {(aRC K e).val, t.centroid ℝ id} : Finset E) =
      {v.val, (aRC K e).val, t.centroid ℝ id} := by ext x; simp
  rw [hunion]
  apply K.aaB.q06 n8
  intro s hs hsub
  exact (Finset.eq_of_subset_of_card_le hsub
    ((K.ks9 (N := 2) hbound s hs).trans_eq hcard.symm)).symm
theorem acCs
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {t u : Finset E} (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htc : t.card = 3) (huc : u.card = 3) (htu : t ≠ u) :
    Disjoint (bVo K e t) (bVo K e u) := by
  have hnot : ({t.centroid ℝ id, u.centroid ℝ id} : Finset E) ∉
      K.aaB.faces := by
    intro hh
    rcases (K.gVC ⟨t, ht⟩ ⟨u, hu⟩).mp hh with hs | hs
    · exact htu (Finset.eq_of_subset_of_card_le hs (by simp only [htc, huc, le_refl]))
    · exact htu (Finset.eq_of_subset_of_card_le hs (by simp only [htc, huc, le_refl])).symm
  apply Set.disjoint_iff_inter_eq_empty.mpr
  rw [bVo, bVo,
    K.aaB.bYL]
  apply K.aaB.bh1
    (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _)))
  intro hf
  apply hnot
  exact K.aaB.down_closed hf (by simp) (Finset.insert_nonempty _ _)
theorem acCt
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
    ∃ a b : K.vertices, ∃ t u : Finset E,
      a ≠ b ∧ e.val = {a, b} ∧ t ≠ u ∧
      (t ∈ K.faces ∧ t.card = 3 ∧ e.val.map (Function.Embedding.subtype _) ⊆ t) ∧
      (u ∈ K.faces ∧ u.card = 3 ∧ e.val.map (Function.Embedding.subtype _) ⊆ u) ∧
      cdD K e = cdC K e a ∪ cdC K e b ∪
        bVo K e t ∪ bVo K e u := by
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp e.property.2
  have hm : e.val.map (Function.Embedding.subtype _) = {a.val, b.val} := by
    simp only [heq, Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
  have hc : (e.val.map (Function.Embedding.subtype _)).card = 2 := by
    rw [Finset.card_map, e.property.2]
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp (k9 _ e.property.1 hc)
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ e.val.map (Function.Embedding.subtype _) ⊆ t :=
    hset.symm.subset (Or.inl rfl)
  have hu : u ∈ K.faces ∧ u.card = 3 ∧ e.val.map (Function.Embedding.subtype _) ⊆ u :=
    hset.symm.subset (Or.inr rfl)
  refine ⟨a, b, t, u, hab, heq, htu, ht, hu, ?_⟩
  apply ngY K hbound e heq
  rwa [hm] at hset
theorem acCu
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t) :
    aK5 K e v ≠ dio K e v t := by
  have hve : v.val ≠ (aRC K e).val := by
    rw [← dKt K v]
    exact fun h ↦ (fyT K e v hv).ne (Subtype.ext h)
  have hvt := gZG K v ht htc
  have eAR := gZE K e ht htc
  have n8 := gZF K e hv ht het
  have hpair : ({v.val, (aRC K e).val} : Finset E) ∈
      K.aaB.faces :=
    K.aaB.down_closed n8 (by simp) (Finset.insert_nonempty _ _)
  intro h
  simp only [aK5, dKt, dio] at h
  have hh : (⟨_, hpair⟩ : K.aaB.faces) = ⟨_, n8⟩ :=
    K.aaB.aGt h
  have hc := congrArg (fun s : K.aaB.faces ↦ s.val.card) hh
  change ({v.val, (aRC K e).val} : Finset E).card =
    ({v.val, (aRC K e).val, t.centroid ℝ id} : Finset E).card at hc
  simp [hve, hvt, eAR] at hc
theorem gZH
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val)
    {t : Finset E} (ht : t ∈ K.faces) (htc : t.card = 3)
    (het : e.val.map (Function.Embedding.subtype _) ⊆ t) :
    aK5 K e v ∉ bVo K e t := by
  intro hx
  exact acCu K e v hv ht htc het
    ((i3g K hbound e v hv ht htc het).subset
      ⟨eES K e v hv, hx⟩)
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem rvq (c : ℝ)
    {D : Set P2} {a b : ℝ}
    (hD : c8 P2 D (frontier D)) (oT : b - a < 32)
    (aa9 : D ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc a b)
    (H : I → P2 ≃ₜ P2) (hzero : H 0 = Homeomorph.refl P2)
    (hfix : ∀ t x, x ∉ interior D → H t x = x)
    (hc : Qf (fun z : I × P2 => H z.1 z.2))
    (hci : Qf (fun z : I × P2 => (H z.1).symm z.2))
    (f fi : (ℝ × P2) → P2)
    (hf : fF f (Icc (0 : ℝ) 1 ×ˢ D))
    (hfi : fF fi (Icc (0 : ℝ) 1 ×ˢ D))
    (hv : ∀ t : I, ∀ x : D, f (t, x) = H t x)
    (hiv : ∀ t : I, ∀ x : D, fi (t, x) = (H t).symm x) :
    ∃ (A : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
      A 0 = Homeomorph.refl Ann ∧
      fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
      (∀ t : I, ∀ x : Ann, F (t, x) = (A t x : P2)) ∧
      (∀ t : I, ∀ x : Ann, Fi (t, x) = ((A t).symm x : P2)) ∧
      Qf (fun z : I × Ann => A z.1 z.2) ∧
      Qf (fun z : I × Ann => (A z.1).symm z.2) ∧
      (∀ t side z, A t (ab3 side z) = ab3 side z) ∧
      (∀ t (x : Ann), (x : P2) ∉ interior ((aXF c) '' D) → A t x = x) ∧
      (∀ t (x : Ann) (y : P2), y ∈ D → (x : P2) = (aXF c) y →
        (A t x : P2) = (aXF c) (H t y)) ∧
      ∀ t (x : Ann) (y : P2) (k : ℤ), y ∈ D →
        (x : P2) = (aXF c) (y + (0, 32 * (k : ℝ))) →
        (A t x : P2) = (aXF c) (H t y + (0, 32 * (k : ℝ))) := by
  obtain ⟨_, hinj, hS, cW, ahb, Q, hQ, hQv⟩ :=
    aceL c hD oT aa9
  let S := (aXF c) '' D
  have gdN (t : I) (x : P2) (hx : x ∉ D) : H t x = x :=
    hfix t x (fun hi => hx (interior_subset hi))
  have aceM (t : I) : MapsTo (H t) D D := by
    intro x hx
    by_contra hn
    have heq : H t x = x := (H t).injective (gdN t (H t x) hn)
    exact hn (heq.symm ▸ hx)
  have aceN (t : I) (x : P2) : x ∈ D ↔ H t x ∈ D := by
    constructor
    · intro hx
      exact aceM t hx
    · intro hx
      by_contra hn
      exact hn ((gdN t x hn) ▸ hx)
  let J (t : I) : D ≃ₜ D := (H t).subtype (aceN t)
  have hJc : Qf (fun z : I × D => J z.1 z.2) :=
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have gdM : Qf (fun z : I × D => (J z.1).symm z.2) :=
    (hci.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  let K (t : I) : S ≃ₜ S := Q.symm.trans ((J t).trans Q)
  have hKc : Qf (fun z : I × S => K z.1 z.2) :=
    Q.continuous.comp (hJc.comp (continuous_fst.prodMk (Q.symm.continuous.comp continuous_snd)))
  have hKci : Qf (fun z : I × S => (K z.1).symm z.2) :=
    Q.continuous.comp (gdM.comp (continuous_fst.prodMk (Q.symm.continuous.comp continuous_snd)))
  have a0F : K 0 = Homeomorph.refl S := by
    apply Homeomorph.ext
    intro x
    change Q (J 0 (Q.symm x)) = x
    have hj : J 0 (Q.symm x) = Q.symm x := Subtype.ext (by
      change H 0 (Q.symm x) = (Q.symm x : P2)
      rw [hzero]
      rfl)
    rw [hj, Q.apply_symm_apply]
  have cDa (t : I) (x : S) (hx : (x : P2) ∈ frontier S) : K t x = x := by
    have hx' : (Q.symm x : P2) ∈ frontier D := by
      obtain ⟨y, hy, hxy⟩ := cW.symm ▸ hx
      have hyD := hD.1 hy
      have hQxy : Q ⟨y, hyD⟩ = x := Subtype.ext ((hQv _).trans hxy)
      rw [← hQxy, Q.symm_apply_apply]
      exact hy
    have hj : J t (Q.symm x) = Q.symm x := Subtype.ext (hfix t _ hx'.2)
    change Q (J t (Q.symm x)) = x
    rw [hj, Q.apply_symm_apply]
  obtain ⟨q, hq, hqv⟩ := br8.i1z
    Q hQ J f hf hv
  obtain ⟨qi, hqi, hqiv⟩ := br8.i1z
    Q hQ (fun t => (J t).symm) fi hfi hiv
  obtain ⟨A, F, Fi, hA0, hF, hFi, hFv, b3O, hAc, iRc, apy, hoff, hlocal⟩ :=
    aceR hS.isCompact.isClosed ahb K a0F
      cDa hKc hKci q qi hq hqi hqv hqiv
  have afT (t : I) (x : Ann) (y : P2) (hy : y ∈ D)
      (hxy : (x : P2) = (aXF c) y) :
      (A t x : P2) = (aXF c) (H t y) := by
    let z : S := Q ⟨y, hy⟩
    have hz : (z : P2) = (x : P2) := (hQv _).trans hxy.symm
    have egC : (z : P2) ∈ Ann := hz.symm ▸ x.property
    have hsub : (⟨z, egC⟩ : Ann) = x := Subtype.ext hz
    have h := hlocal t z egC
    rw [hsub] at h
    change (A t x : P2) = (Q (J t (Q.symm (Q ⟨y, hy⟩))) : P2) at h
    rw [Q.symm_apply_apply, hQv] at h
    exact h
  refine ⟨A, F, Fi, hA0, hF, hFi, hFv, b3O, hAc, iRc, apy, hoff, afT, ?_⟩
  intro t x y k hy hxy
  rw [rvr] at hxy ⊢
  exact afT t x y hy hxy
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
theorem acfw (n : ℤ) (s u : ℝ)
    (hu : u ∈ Icc (-1 : ℝ) 1) :
    (b3P n
      ⟨aen 8 (by norm_num) ((s : Circle), u),
        _root_.dO.ax1 (by norm_num) (by norm_num) _ ⟨u, hu⟩⟩ : P2) =
      aen 8 (by norm_num) (((s + 16 * (n : ℝ) * (u + 1) : ℝ) : Circle), u) := by
  let t : I := ⟨(u + 1) / 2, by constructor <;> linarith [hu.1, hu.2]⟩
  have ht : 2 * (t : ℝ) - 1 = u := by dsimp [t]; ring
  have hp : (⟨aen 8 (by norm_num) ((s : Circle), u),
      _root_.dO.ax1 (by norm_num) (by norm_num) _ ⟨u, hu⟩⟩ : Ann) =
      axd (t, (s : Circle)) := by
    apply Subtype.ext
    rw [cWT]
    change aen 8 (by norm_num) ((s : Circle), u) =
      aen 8 (by norm_num) ((s : Circle), 2 * (t : ℝ) - 1)
    rw [ht]
  rw [hp, kq1, cWT]
  change aen 8 (by norm_num) ((s : Circle) + ((32 * (n : ℝ) * (t : ℝ) : ℝ) : Circle),
    2 * (t : ℝ) - 1) = _
  rw [ht, ← AddCircle.coe_add]
  congr 2
  apply congrArg (fun z : ℝ => (z : Circle))
  change s + 32 * (n : ℝ) * ((u + 1) / 2) = s + 16 * (n : ℝ) * (u + 1)
  ring
theorem acfa
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma)
    (f : ℝ → P2) (hf : fF f (Icc 0 1))
    (hfv : ∀ t : I, f t = (gamma t : P2))
    (hzero : gamma 0 = ab3 false 0)
    (hone : gamma 1 = ab3 true 0) :
    ∃ (n : ℤ) (r : ℝ → P2), fF r (Icc 0 1) ∧
      InjOn r (Icc 0 1) ∧ r 0 = (0, -1) ∧ r 1 = (0, 1) ∧
      (∀ t : I, (r t).2 = depth 8 (gamma t : P2)) ∧
      (∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) =
        (b3P (-n) (gamma t) : P2)) ∧
      ∀ (t s : I) (k : ℤ), r t = r s + (32 * (k : ℝ), 0) → t = s ∧ k = 0 := by
  obtain ⟨n, r, hr, hri, hr0, hr1, ahb, r8, aXZ⟩ :=
    rvO gamma hinj f hf hfv hzero hone
  let A : P2 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap -
      (16 * (n : ℝ)) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ P2 1)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hA (z : P2) : A z = (z.1 - 16 * (n : ℝ) * (z.2 + 1), z.2) := rfl
  have hAi : Function.Injective A := by
    intro x y hxy
    have hh := congrArg Prod.snd hxy
    have ha := congrArg Prod.fst hxy
    rw [hA, hA] at hh ha
    apply Prod.ext
    · dsimp only at hh ha
      rw [hh] at ha
      linarith
    · exact hh
  refine ⟨n, A ∘ r, hr.postcomp A, hAi.injOn.comp hri (mapsTo_univ _ _), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hr0, hA]
    norm_num
  · simp only [Function.comp_apply, hr1, hA]
    apply Prod.ext <;> dsimp <;> ring
  · intro t
    exact ahb t
  · intro t
    have hu : (r t).2 ∈ Icc (-1 : ℝ) 1 :=
      (ahb t).symm ▸ arO.mp (gamma t).property
    have hg : gamma t =
        ⟨aen 8 (by norm_num) (((r t).1 : Circle), (r t).2),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ ⟨_, hu⟩⟩ :=
      Subtype.ext                          (r8 t).symm
    rw [hg, acfw (-n) _ _ hu]
    simp only [Function.comp_apply, hA, Int.cast_neg]
    congr 2
    apply congrArg (fun z : ℝ => (z : Circle))
    ring
  · intro t s k h
    apply aXZ t s k
    have hh := congrArg Prod.snd h
    have ha := congrArg Prod.fst h
    simp only [Function.comp_apply, hA, Prod.fst_add, Prod.snd_add, add_zero] at hh ha
    apply Prod.ext
    · change (r t).1 = (r s).1 + 32 * (k : ℝ)
      rw [hh] at ha
      linarith
    · simpa only [Prod.snd_add, add_zero] using hh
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
theorem bHk.rv3 {G : Ann ≃ₜ Ann}
    (hG : bHk G) (side : Bool) (x : Ann) :
    depth 8 (G x : P2) = (if side then 1 else -1) ↔
      depth 8 (x : P2) = (if side then 1 else -1) := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (beC side).symm.subset hx
    have he : x = ab3 side z :=
      G.injective (hz.symm.trans (hG.aia side z).symm)
    rw [he, bcZ]
  · intro hx
    obtain ⟨z, rfl⟩ := (beC side).symm.subset hx
    rw [hG.aia, bcZ]
theorem bHk.acgv {G : Ann ≃ₜ Ann}
    (hG : bHk G) (x : Ann) :
    depth 8 (G x : P2) ∈ Ioo (-1 : ℝ) 1 ↔ depth 8 (x : P2) ∈ Ioo (-1 : ℝ) 1 := by
  have hb := arO.mp x.property
  have hbG := arO.mp (G x).property
  have hneg := hG.rv3 false x
  have hpos := hG.rv3 true x
  simp only [Bool.false_eq_true, ↓reduceIte] at hneg
  simp only [↓reduceIte] at hpos
  constructor
  · intro hx
    refine ⟨lt_of_le_of_ne hb.1 ?_, lt_of_le_of_ne hb.2 ?_⟩
    · intro he
      exact hx.1.ne ((hneg.mpr he.symm).symm)
    · intro he
      exact hx.2.ne (hpos.mpr he)
  · intro hx
    refine ⟨lt_of_le_of_ne hbG.1 ?_, lt_of_le_of_ne hbG.2 ?_⟩
    · intro he
      exact hx.1.ne ((hneg.mp he.symm).symm)
    · intro he
      exact hx.2.ne (hpos.mp he)
theorem aceI
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma)
    (f : ℝ → P2) (hf : fF f (Icc 0 1))
    (hfv : ∀ t : I, f t = (gamma t : P2))
    (foO : gamma 0 = ab3 false 0)
    (d6Q : gamma 1 = ab3 true 0)
    (kZ : ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
      depth 8 (gamma t : P2) ∈ Ioo (-1 : ℝ) 1)
    (r₀ : ℝ → P2) (hr₀ : fF r₀ (Icc 0 1))
    (ncS : r₀ 0 = (0, -1)) (ncT : r₀ 1 = (0, 1))
    (dGR : ∀ t : I, (r₀ t).2 ∈ Icc (-1 : ℝ) 1)
    (i1M : ∀ t : I, aen 8 (by norm_num)
      (((r₀ t).1 : Circle), (r₀ t).2) = gamma t)
    (G : Ann ≃ₜ Ann) (hG : bHk G) :
    ∃ r : ℝ → P2, fF r (Icc 0 1) ∧
      InjOn r (Icc 0 1) ∧ r 0 = (0, -1) ∧ r 1 = (0, 1) ∧
      (∀ t : I, (r t).2 = depth 8 (G (gamma t) : P2)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = G (gamma t)) ∧
      ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0 := by
  obtain ⟨r, hr, hi, hr0, hr1, ahb, r8, adx⟩ :=
    acfC gamma hinj f hf hfv
      foO d6Q r₀ hr₀ ncS ncT dGR i1M G hG
  refine ⟨r, hr, hi, hr0, hr1, ahb, ?_, ?_, r8, ?_⟩
  · intro t ht
    rw [ahb ⟨t, ht⟩]
    exact arO.mp (G (gamma ⟨t, ht⟩)).property
  · intro t ht
    rw [ahb ⟨t, ht.1.le, ht.2.le⟩]
    exact (hG.acgv _).mpr (kZ ⟨t, ht.1.le, ht.2.le⟩ ht)
  · intro s t hs ht k heq
    obtain ⟨hst, hk⟩ := adx ⟨s, hs⟩ ⟨t, ht⟩ k heq
    exact ⟨congrArg (fun u : I => (u : ℝ)) hst, hk⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
def aEi (r : ℝ → P2) (c : ℝ) (t : ℝ) : P2 :=
  ((r t).2, (r t).1 - c)
def ejU : Set P2 := Icc (-1 : ℝ) 1 ×ˢ Ici (0 : ℝ)
theorem i1N {z : P2} (hz : z ∈ ejU) :
    z ∈ frontier ejU ↔ z.1 = -1 ∨ z.1 = 1 ∨ z.2 = 0 := by
  have hclosed : IsClosed ejU := isClosed_Icc.prod isClosed_Ici
  rw [frontier, hclosed.closure_eq, mem_sdiff, and_iff_right hz]
  rw [ejU, interior_prod_eq, interior_Icc, interior_Ici]
  change ¬ ((-1 < z.1 ∧ z.1 < 1) ∧ 0 < z.2) ↔ _
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    apply h
    exact ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm hn.1), lt_of_le_of_ne hz.1.2 hn.2.1⟩,
      lt_of_le_of_ne hz.2 (Ne.symm hn.2.2)⟩
  · intro h hh
    rcases h with h | h | h <;> linarith [hh.1.1, hh.1.2, hh.2]
theorem acgb {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    (acR : (r 0).2 = -1) (htop : (r 1).2 = 1)
    {c : ℝ} (h0 : (r 0).1 ≠ c) (h1 : (r 1).1 ≠ c)
    (hfinite : {t ∈ Icc (0 : ℝ) 1 | (r t).1 = c}.Finite)
    (hreg : ∀ x ∈ Icc (0 : ℝ) 1, (r x).1 = c →
      ∃ u v m : ℝ, u < x ∧ x < v ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, (r y).1 - c = m * (y - x)) :
    ∃ J : Finset (ℝ × ℝ),
      (∀ p ∈ J, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
        c8 ℝ (aEi r c '' Icc p.1 p.2)
          {aEi r c p.1, aEi r c p.2} ∧
        aEi r c p.1 ≠ aEi r c p.2 ∧
        aEi r c '' Icc p.1 p.2 ⊆ ejU ∧
        (aEi r c '' Icc p.1 p.2) ∩ frontier ejU =
          {aEi r c p.1, aEi r c p.2}) ∧
      (∀ p ∈ J, ∀ q ∈ J, p ≠ q →
        Disjoint (aEi r c '' Icc p.1 p.2)
          (aEi r c '' Icc q.1 q.2)) ∧
      (aEi r c '' Icc (0 : ℝ) 1) ∩ ejU =
        ⋃ p ∈ J, aEi r c '' Icc p.1 p.2 := by
  let f : ℝ → ℝ := fun t => (r t).1
  have hf : fF f (Icc 0 1) :=
    hr.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  obtain ⟨J, hJ, hdis, hcover⟩ :=
    acgc hf h0 h1 hfinite hreg
  let A : P2 →ᴬ[ℝ] P2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap - ContinuousAffineMap.const ℝ P2 c)
  have hq : fF (aEi r c) (Icc 0 1) := hr.postcomp A
  have hqi : InjOn (aEi r c) (Icc 0 1) := by
    intro s hs t ht h
    apply hi hs ht
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg Prod.snd h
    apply Prod.ext
    · change (r s).1 - c = (r t).1 - c at hsnd
      linarith
    · exact hfst
  have hsub (p : P2) (hp : p ∈ J) : Icc p.1 p.2 ⊆ Icc (0 : ℝ) 1 := by
    obtain ⟨ha, _, hb, _⟩ := hJ p hp
    exact fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hmem (p : P2) (hp : p ∈ J) (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      aEi r c t ∈ ejU := by
    have oW : c ≤ f t := (hcover.symm.subset (mem_iUnion₂.mpr ⟨p, hp, ht⟩)).2
    exact ⟨ju t (hsub p hp ht), sub_nonneg.mpr oW⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨ha, hab, hb, hfa, hfb, _, _, hpos⟩ := hJ p hp
    have hball : c8 ℝ (aEi r c '' Icc p.1 p.2)
        {aEi r c p.1, aEi r c p.2} := by
      simpa only [image_pair] using
        (aa2 hab).aqT hq (hsub p hp) hqi
    have j6 {t : ℝ} (ht : t = p.1 ∨ t = p.2) :
        aEi r c t ∈ frontier ejU := by
      rcases ht with rfl | rfl
      · rw [i1N (hmem p hp _ ⟨le_rfl, hab.le⟩)]
        rcases hfa with h | h
        · exact Or.inl (by change (r p.1).2 = -1; rw [h, acR])
        · exact Or.inr (Or.inr (sub_eq_zero.mpr h))
      · rw [i1N (hmem p hp _ ⟨hab.le, le_rfl⟩)]
        rcases hfb with h | h
        · exact Or.inr (Or.inl (by change (r p.2).2 = 1; rw [h, htop]))
        · exact Or.inr (Or.inr (sub_eq_zero.mpr h))
    refine ⟨ha, hab, hb, hball,
      (fun h => hab.ne (hqi (hsub p hp ⟨le_rfl, hab.le⟩)
        (hsub p hp ⟨hab.le, le_rfl⟩) h)),
      (by rintro _ ⟨t, ht, rfl⟩; exact hmem p hp t ht), ?_⟩
    apply Subset.antisymm
    · rintro _ ⟨⟨t, ht, rfl⟩, dbF⟩
      by_cases hta : t = p.1
      · simp [hta]
      by_cases htb : t = p.2
      · simp [htb]
      have hti : t ∈ Ioo p.1 p.2 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
      have hH := kZ t ⟨ha.trans_lt hti.1, hti.2.trans_le hb⟩
      have hP := hpos t hti
      rcases (i1N (hmem p hp t ht)).mp dbF with h | h | h
      · exact (hH.1.ne' h).elim
      · exact (hH.2.ne h).elim
      · change (r t).1 - c = 0 at h
        exact (not_lt_of_ge (by dsimp [f]; linarith) hP).elim
    · rintro _ (rfl | rfl)
      · exact ⟨mem_image_of_mem _ ⟨le_rfl, hab.le⟩, j6 (Or.inl rfl)⟩
      · exact ⟨mem_image_of_mem _ ⟨hab.le, le_rfl⟩, j6 (Or.inr rfl)⟩
  · intro p hp q hq hpq
    apply disjoint_left.mpr
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    have heq := hqi (hsub q hq ht) (hsub p hp hs) hts
    exact disjoint_left.mp (hdis p hp q hq hpq) hs (heq ▸ ht)
  · apply Subset.antisymm
    · rintro _ ⟨⟨t, ht, rfl⟩, htD⟩
      have oW : c ≤ f t := by
        have hh := htD.2
        change 0 ≤ (r t).1 - c at hh
        dsimp [f]; linarith
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp (hcover.subset ⟨ht, oW⟩)
      exact mem_iUnion₂.mpr ⟨p, hp, mem_image_of_mem _ htp⟩
    · intro z hz
      obtain ⟨p, hp, t, ht, rfl⟩ := mem_iUnion₂.mp hz
      exact ⟨mem_image_of_mem _ (hsub p hp ht), hmem p hp t ht⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
local notation "V3" => (Fin 3 → ℝ)
theorem acdW
    {E X ι : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    (e : ι → Qa X V3) {R : Set X} (he : j3 e R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {eps delta : ℝ} (oQ : 0 < eps) (hed : eps < delta)
    (c : E × ℝ → X)
    (apZ : e5 e c (K.space ×ˢ Icc (0 : ℝ) delta))
    (hemb : IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) delta) => c z))
    (hmap : MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) R)
    (i0h : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) eps))))
    (kqV : IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) delta))))
    (HB : K.space ≃ₜ frontier R) (hbase : ∀ x : K.space, c (x, 0) = HB x)
    (H : I → K.space ≃ₜ K.space)
    (hc : Qf (fun z : I × K.space => H z.1 z.2))
    (hci : Qf (fun z : I × K.space => (H z.1).symm z.2))
    (hzero : ∀ x, H 0 x = x)
    (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ K.space))
    (hvalue : ∀ t : I, ∀ x : K.space, track ((t : ℝ), x) = (H t x : E)) :
    ∃ G : I → R ≃ₜ R,
      Qf (fun z : I × R => G z.1 z.2) ∧
      Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
      (∀ t : I, bbz e e (G t)) ∧
      (∀ t : I, ∀ z : (K.space ×ˢ Icc (0 : ℝ) eps),
        (G t ⟨c z, hmap ⟨z.property.1, z.property.2.1, z.property.2.2.trans hed.le⟩⟩ : X) =
          c (cM4 oQ H hc hci t z)) ∧
      (∀ t : I, ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G t x = x) ∧
      (∀ t : I, ∀ x : K.space,
        (G t ⟨HB x, he.closed.frontier_subset (HB x).property⟩ : X) = HB (H t x)) ∧
      (∀ t : I, ∀ x : K.space,
        G t ⟨c (x, eps), hmap ⟨x.property, oQ.le, hed.le⟩⟩ =
          ⟨c (x, eps), hmap ⟨x.property, oQ.le, hed.le⟩⟩) := by
  have hsub : K.space ×ˢ Icc (0 : ℝ) eps ⊆ K.space ×ˢ Icc (0 : ℝ) delta :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hed.le⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK oQ
  have acdX : e5 e c (K.space ×ˢ Icc (0 : ℝ) eps) := by
    have h := apZ.restrict_finite J hJ (hJs.subset.trans hsub)
    exact hJs ▸ h
  obtain ⟨G, hG, hGi, aoQ, cQ, acdY, hout, o9, hinner⟩ :=
    acdZ e K hK oQ c acdX
      (hemb.comp (IsEmbedding.inclusion hsub)) (hmap.mono_left hsub) i0h
      H hc hci hzero track bnK hvalue
  have cW : frontier R ⊆ c '' (K.space ×ˢ Icc (0 : ℝ) eps) := by
    intro x hx
    obtain ⟨z, hz⟩ := HB.surjective ⟨x, hx⟩
    exact ⟨(z, 0), ⟨z.property, le_rfl, oQ.le⟩,
      (hbase z).trans (congrArg Subtype.val hz)⟩
  refine ⟨G, hG, hGi, aoQ, ?_, cQ, hout, ?_, hinner⟩
  · intro t
    have hm := rvd oQ H hc hci track bnK hvalue t
    refine ⟨rvc e he K hK oQ hed c apZ hemb hmap
      kqV cW ⟨G t, (G t).continuous⟩ _ hm (cQ t) (hout t), ?_⟩
    apply rvc e he K hK oQ hed c apZ hemb hmap
      kqV cW ⟨(G t).symm, (G t).symm.continuous⟩ _ hm.symm (acdY t)
    intro x hx
    change (G t).symm x = x
    apply (G t).injective
    rw [(G t).apply_symm_apply, hout t x hx]
  · intro t x
    have hx : (⟨c (x, 0), hmap (hsub ⟨x.property, le_rfl, oQ.le⟩)⟩ : R) =
        ⟨HB x, he.closed.frontier_subset (HB x).property⟩ := Subtype.ext (hbase x)
    have h := o9 t x
    rw [hx, hbase] at h
    exact h
theorem rve
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R U : Set X}
    (he : j3 e R) (hR : Qg R) (hne : (interior R).Nonempty)
    (hU : IsOpen U) (hBU : frontier R ⊆ U) :
    ∃ (s : Finset R) (K : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : K.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X) (delta : ℝ),
      K.faces.Finite ∧ 0 < delta ∧ delta ≤ 1 / 2 ∧
      e5 e c (K.space ×ˢ Icc (0 : ℝ) delta) ∧
      IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) delta) => c z) ∧
      MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) R ∧
      MapsTo c (K.space ×ˢ Icc (0 : ℝ) delta) U ∧
      (∀ x : K.space, c (x, 0) = HB x) ∧
      ∀ (H : I → K.space ≃ₜ K.space)
        (_hc : Qf (fun z : I × K.space => H z.1 z.2))
        (_hci : Qf (fun z : I × K.space => (H z.1).symm z.2))
        (_hzero : ∀ x, H 0 x = x)
        (track : (ℝ × (s → ℝ × V3)) → (s → ℝ × V3)),
        fF track (Icc (0 : ℝ) 1 ×ˢ K.space) →
        (∀ t : I, ∀ x : K.space, track ((t : ℝ), x) = (H t x : s → ℝ × V3)) →
        ∃ G : I → R ≃ₜ R,
          Qf (fun z : I × R => G z.1 z.2) ∧
          Qf (fun z : I × R => (G z.1).symm z.2) ∧ G 0 = Homeomorph.refl R ∧
          (∀ t : I, bbz e e (G t)) ∧
          (∀ t : I, ∀ x : K.space,
            (G t ⟨HB x, he.closed.frontier_subset (HB x).property⟩ : X) = HB (H t x)) ∧
          (∀ t : I, ∀ x : R, (x : X) ∉ U → G t x = x) ∧
          (∀ t : I, ∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) (delta / 2)) → G t x = x) ∧
          (∀ t : I, ∀ x : R, (x : X) ∈ c '' (K.space ×ˢ {delta / 2}) → G t x = x) := by
  classical
  obtain ⟨s, K, HB, c, hK, apZ, hemb, hmap, hbase, _, delta, hd, a8Z, fhG, hopen⟩ :=
    he.i1n hR hne hU hBU
  have hd1 : delta ≤ 1 := by linarith
  have enW : K.space ×ˢ Icc (0 : ℝ) delta ⊆ K.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hd1⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK hd
  have kqW : e5 e c (K.space ×ˢ Icc (0 : ℝ) delta) := by
    have h := apZ.restrict_finite J hJ (hJs.subset.trans enW)
    exact hJs ▸ h
  have rvf := hemb.comp (IsEmbedding.inclusion enW)
  have ncx := hmap.mono_left enW
  refine ⟨s, K, HB, c, delta, hK, hd, a8Z, kqW, rvf, ncx, fhG, hbase, ?_⟩
  intro H hc hci hzero track bnK hvalue
  have oQ : 0 < delta / 2 := half_pos hd
  have gYs : delta / 2 < delta := half_lt_self hd
  obtain ⟨G, hG, hGi, aoQ, anu, _, hout, o9, hinner⟩ :=
    acdW e he K hK oQ gYs c kqW rvf ncx
      (hopen _ oQ gYs.le) (hopen _ hd le_rfl) HB hbase
      H hc hci hzero track bnK hvalue
  refine ⟨G, hG, hGi, aoQ, anu, o9, ?_, hout, ?_⟩
  · intro t x hx
    apply hout t x
    rintro ⟨z, hz, hzx⟩
    exact hx (hzx ▸ fhG ⟨hz.1, hz.2.1, hz.2.2.trans gYs.le⟩)
  · intro t x hx
    obtain ⟨z, hz, hzx⟩ := hx
    have aB0 : z = (z.1, delta / 2) := Prod.ext rfl hz.2
    have hxval : (⟨c ((⟨z.1, hz.1⟩ : K.space), delta / 2),
        ncx ⟨hz.1, oQ.le, gYs.le⟩⟩ : R) = x := by
      apply Subtype.ext
      exact (congrArg c aB0).symm.trans hzx
    have h := hinner t ⟨z.1, hz.1⟩
    rw [hxval] at h
    exact h
end PoincareMT.aY.br8
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem acd1
    {E V X ι : Type*}
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
    [Qb X]
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {K : SimplicialComplex ℝ E} {S B : Set X}
    (H : K.space ≃ₜ S) (F : E → X)
    (hF : e5 e F K.space) (aos : ∀ x : K.space, F x = (H x : X))
    (A : Ann ≃ₜ B) (hBS : B ⊆ S)
    (j : P2 → X) (hj : e5 e j Ann)
    (aOM : ∀ z : Ann, j z = (A z : X)) :
    ∃ (C : Set E) (hCK : C ⊆ K.space) (q : Ann ≃ₜ C),
      Qg C ∧ IsClosed C ∧ q.f8 ∧ q.symm.f8 ∧
      (∀ z : Ann, (q z : E) = (H.symm ⟨A z, hBS (A z).property⟩ : E)) ∧
      (∀ z : Ann, (H ⟨q z, hCK (q z).property⟩ : X) = (A z : X)) ∧
      ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = C := by
  obtain ⟨J, hJ, hJs⟩ := _root_.dO.c4T
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  let T : J.space ≃ₜ Ann := Homeomorph.setCongr hJs
  let gamma : C(J.space, S) := (ContinuousMap.inclusion hBS).comp
    ((⟨A, A.continuous⟩ : C(Ann, B)).comp ⟨T, T.continuous⟩)
  obtain ⟨v, hv, bvh⟩ := ncg
    e lV H F hF aos J hJ gamma j (hJs.symm ▸ hj) (fun z => aOM (T z))
  have rv7 : fF v Ann := hJs ▸ hv
  let f : Ann → E := fun z => (H.symm ⟨A z, hBS (A z).property⟩ : E)
  have hfi : IsEmbedding f := IsEmbedding.subtypeVal.comp
    (H.symm.isEmbedding.comp ((IsEmbedding.inclusion hBS).comp A.isEmbedding))
  let C : Set E := range f
  have hCK : C ⊆ K.space := by
    rintro x ⟨z, rfl⟩
    exact (H.symm ⟨A z, hBS (A z).property⟩).property
  let q : Ann ≃ₜ C := hfi.toHomeomorph
  have bIj (z : Ann) : (q z : E) = (H.symm ⟨A z, hBS (A z).property⟩ : E) := rfl
  have akv : q.f8 := by
    refine ⟨v, rv7, ?_⟩
    intro z
    exact (bvh (T.symm z)).symm
  let : CompactSpace Ann := isCompact_iff_compactSpace.mp rv7.isCompact
  have hcompact : Qg C := isCompact_range hfi.continuous
  have hfinite : ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = C := by
    obtain ⟨_, ⟨L, hL, hLs, _⟩, _⟩ := akv.symm
    exact ⟨L, hL, hLs⟩
  refine ⟨C, hCK, q, hcompact, hcompact.isClosed, akv, akv.symm, bIj, ?_, hfinite⟩
  intro z
  exact congrArg (fun x : S => (x : X)) (H.apply_symm_apply ⟨A z, hBS (A z).property⟩)
theorem rv8
    {E X : Type*} [Qb E] [Qb X]
    {D C : Set E} {S B : Set X}
    (H : D ≃ₜ S) (A : Ann ≃ₜ B) (q : Ann ≃ₜ C) (hCD : C ⊆ D)
    (hvalue : ∀ z : Ann, (H ⟨q z, hCD (q z).property⟩ : X) = (A z : X))
    (x : D) :
    (x : E) ∈ dO.a6b q ↔
      (H x : X) ∈ dO.a6b A := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨A (q.symm y), ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, A.symm_apply_apply] using hy
    · have h := hvalue (q.symm y)
      rw [q.apply_symm_apply] at h
      exact h.symm.trans (congrArg (fun z : D => (H z : X)) (Subtype.ext hyx))
  · rintro ⟨y, hy, hyx⟩
    refine ⟨q (A.symm y), ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, q.symm_apply_apply] using hy
    · have h : (⟨q (A.symm y), hCD (q (A.symm y)).property⟩ : D) = x := by
        apply H.injective
        apply Subtype.ext
        exact (hvalue (A.symm y)).trans (by simpa only [A.apply_symm_apply] using hyx)
      exact congrArg Subtype.val h
theorem ncy
    {E X : Type*} [Qb E] [Qb X]
    {D C : Set E} {S B : Set X}
    (H : D ≃ₜ S) (A : Ann ≃ₜ B) (q : Ann ≃ₜ C) (hCD : C ⊆ D)
    (hvalue : ∀ z : Ann, (H ⟨q z, hCD (q z).property⟩ : X) = (A z : X))
    (hopen : IsOpen ((Subtype.val : S → X) ⁻¹' dO.a6b A)) :
    IsOpen ((Subtype.val : D → E) ⁻¹' dO.a6b q) := by
  have heq : (Subtype.val : D → E) ⁻¹' dO.a6b q =
      H ⁻¹' ((Subtype.val : S → X) ⁻¹' dO.a6b A) := by
    ext x
    exact rv8 H A q hCD hvalue x
  rw [heq]
  exact hopen.preimage H.continuous
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology
namespace PoincareMT.aY.dO
local notation "Ann" => m9 8 1
variable {X T : Type*} [Qb X] [Qb T]
  {B S : Set X}
def dia (A : Ann ≃ₜ B) (hBS : B ⊆ S) :
    Ann ≃ₜ ((Subtype.val : S → X) ⁻¹' B) where
  toFun x := ⟨⟨A x, hBS (A x).property⟩, (A x).property⟩
  invFun y := A.symm ⟨y.1.1, y.2⟩
  left_inv x := A.symm_apply_apply x
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : B => (z : X)) (A.apply_symm_apply ⟨y.1.1, y.2⟩)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
private theorem acgD
    (A : Ann ≃ₜ B) (hBS : B ⊆ S)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (x : (Subtype.val : S → X) ⁻¹' B)
    (hx : (x : S) ∈ frontier ((Subtype.val : S → X) ⁻¹' B)) :
    depth 8 ((dia A hBS).symm x : ℝ × ℝ) = -1 ∨
      depth 8 ((dia A hBS).symm x : ℝ × ℝ) = 1 := by
  have hd := arO.mp
    ((dia A hBS).symm x).property
  have hn : ¬ (-1 < depth 8 ((dia A hBS).symm x : ℝ × ℝ) ∧
      depth 8 ((dia A hBS).symm x : ℝ × ℝ) < 1) := by
    intro hm
    have hm' : (x : S) ∈ (Subtype.val : S → X) ⁻¹' a6b A :=
      (gdJ A ⟨x.1.1, x.2⟩).mpr hm
    have hi : (x : S) ∈ interior ((Subtype.val : S → X) ⁻¹' B) :=
      mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hmark.mem_nhds hm')
          (fun y hy => cM3 A hy))
    exact hx.2 hi
  by_cases h : depth 8 ((dia A hBS).symm x : ℝ × ℝ) = -1
  · exact Or.inl h
  · exact Or.inr (le_antisymm hd.2 (not_lt.mp (fun hh => hn ⟨lt_of_le_of_ne hd.1 (Ne.symm h), hh⟩)))
private theorem nc5
    (A : Ann ≃ₜ B) (hBS : B ⊆ S)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : Ann ≃ₜ Ann)
    (hfix : ∀ x : Ann, depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G x = x)
    (x : (Subtype.val : S → X) ⁻¹' B)
    (hx : (x : S) ∈ frontier ((Subtype.val : S → X) ⁻¹' B)) :
    ((dia A hBS).symm.trans
      (G.trans (dia A hBS))) x = x := by
  change dia A hBS (G ((dia A hBS).symm x)) = x
  rw [hfix _ (acgD A hBS hmark x hx)]
  exact (dia A hBS).apply_symm_apply x
noncomputable def dvt
    (A : Ann ≃ₜ B) (hBS : B ⊆ S) (hB : IsClosed B)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : Ann ≃ₜ Ann)
    (hfix : ∀ x : Ann, depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G x = x) : S ≃ₜ S :=
  ((dia A hBS).symm.trans
      (G.trans (dia A hBS))).aY7
    (hB.preimage continuous_subtype_val)
    (nc5 A hBS hmark G hfix)
theorem gYH
    (A : Ann ≃ₜ B) (hBS : B ⊆ S) (hB : IsClosed B)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : Ann ≃ₜ Ann)
    (hfix : ∀ x : Ann, depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G x = x) (x : Ann) :
    dvt A hBS hB hmark G hfix ⟨A x, hBS (A x).property⟩ =
      ⟨A (G x), hBS (A (G x)).property⟩ := by
  unfold dvt
  rw [Homeomorph.bBo (x := (⟨A x, hBS (A x).property⟩ : S))
    _ _ _ (show (⟨A x, hBS (A x).property⟩ : S) ∈
      (Subtype.val : S → X) ⁻¹' B from (A x).property)]
  apply Subtype.ext
  change (A (G (A.symm (A x))) : X) = (A (G x) : X)
  rw [A.symm_apply_apply]
theorem rvg
    (A : Ann ≃ₜ B) (hBS : B ⊆ S) (hB : IsClosed B)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : T → Ann ≃ₜ Ann) (hc : Qf (fun z : T × Ann => G z.1 z.2))
    (hfix : ∀ t (x : Ann), depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G t x = x) :
    Qf (fun z : T × S =>
      dvt A hBS hB hmark (G z.1) (hfix z.1) z.2) := by
  let C := dia A hBS
  have h : Qf (fun z : T × ((Subtype.val : S → X) ⁻¹' B) =>
      (C.symm.trans ((G z.1).trans C)) z.2) :=
    C.continuous.comp (hc.comp
      (continuous_fst.prodMk (C.symm.continuous.comp continuous_snd)))
  exact Homeomorph.gYF
    (fun t => C.symm.trans ((G t).trans C))
    (hB.preimage continuous_subtype_val) h
    (fun t => nc5 A hBS hmark (G t) (hfix t))
theorem acd2
    (A : Ann ≃ₜ B) (hBS : B ⊆ S) (hB : IsClosed B)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : T → Ann ≃ₜ Ann) (hc : Qf (fun z : T × Ann => (G z.1).symm z.2))
    (hfix : ∀ t (x : Ann), depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G t x = x) :
    Qf (fun z : T × S =>
      (dvt A hBS hB hmark (G z.1) (hfix z.1)).symm z.2) := by
  let C := dia A hBS
  have h : Qf (fun z : T × ((Subtype.val : S → X) ⁻¹' B) =>
      (C.symm.trans ((G z.1).trans C)).symm z.2) :=
    C.continuous.comp (hc.comp
      (continuous_fst.prodMk (C.symm.continuous.comp continuous_snd)))
  exact Homeomorph.kqN
    (fun t => C.symm.trans ((G t).trans C))
    (hB.preimage continuous_subtype_val) h
    (fun t => nc5 A hBS hmark (G t) (hfix t))
theorem i1F
    (A : Ann ≃ₜ B) (hBS : B ⊆ S) (hB : IsClosed B)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : Ann ≃ₜ Ann)
    (hfix : ∀ x : Ann, depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G x = x)
    (x : S) (hx : (x : X) ∉ a6b A) :
    dvt A hBS hB hmark G hfix x = x := by
  by_cases hxB : (x : X) ∈ B
  · let z : Ann := A.symm ⟨x, hxB⟩
    have hval : (⟨A z, hBS (A z).property⟩ : S) = x := by
      apply Subtype.ext
      exact congrArg (fun y : B => (y : X)) (A.apply_symm_apply ⟨x, hxB⟩)
    have hd := arO.mp z.property
    have hn : ¬ (-1 < depth 8 (z : ℝ × ℝ) ∧ depth 8 (z : ℝ × ℝ) < 1) :=
      fun hz => hx ((gdJ A ⟨x, hxB⟩).mpr hz)
    have rP : depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 := by
      by_cases h : depth 8 (z : ℝ × ℝ) = -1
      · exact Or.inl h
      · exact Or.inr (le_antisymm hd.2
          (not_lt.mp (fun hh => hn ⟨lt_of_le_of_ne hd.1 (Ne.symm h), hh⟩)))
    conv_lhs => rw [← hval]
    rw [gYH, hfix z rP]
    exact hval
  · exact Homeomorph.b7E _ _ _
      (show x ∉ (Subtype.val : S → X) ⁻¹' B from hxB)
theorem acd3
    (A : Ann ≃ₜ B) (hBS : B ⊆ S) (hB : IsClosed B)
    (hmark : IsOpen ((Subtype.val : S → X) ⁻¹' a6b A))
    (G : Ann ≃ₜ Ann)
    (hfix : ∀ x : Ann, depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G x = x) (hG : ∀ x, G x = x) :
    dvt A hBS hB hmark G hfix = Homeomorph.refl S := by
  apply Homeomorph.ext
  intro x
  by_cases hxB : (x : X) ∈ B
  · let z : Ann := A.symm ⟨x, hxB⟩
    have hval : (⟨A z, hBS (A z).property⟩ : S) = x := by
      apply Subtype.ext
      exact congrArg (fun y : B => (y : X)) (A.apply_symm_apply ⟨x, hxB⟩)
    change dvt A hBS hB hmark G hfix x = x
    conv_lhs => rw [← hval]
    rw [gYH, hG z]
    exact hval
  · exact i1F A hBS hB hmark G hfix x
      (fun hx => hxB (cM3 A hx))
end PoincareMT.aY.dO
end
section
open Set Geometry Topology
namespace PoincareMT.aY.aqa
variable {p : ℝ}
def eEC (p : ℝ) : Square p ≃ₜ Square p := Homeomorph.prodComm _ _
@[simp] theorem afAT (z : Square p) : eEC p z = (z.2, z.1) := rfl
@[simp] theorem accC (z : Square p) :
    projection p (eEC p z) = (projection p z).swap := rfl
variable {E : Type*} [Qc E] [Qe ℝ E]
  {K : SimplicialComplex ℝ E} [Fact (0 < p)]
def aGT.swap (M : aGT p K) : aGT p K where
  map := M.map.comp ⟨eEC p, (eEC p).continuous⟩
  surjective := M.surjective.comp (eEC p).surjective
  fibers z w := by
    change M.map (eEC p z) = M.map (eEC p w) ↔ _
    rw [M.fibers, ← eED, ← eED]
    simp only [accC, Prod.swap_inj]
  d0s := by
    obtain ⟨F, hF, hvalue⟩ := M.d0s
    obtain ⟨J, hJ, hJs, q7⟩ := hF
    have hF : fF F (aMN p) := ⟨J, hJ, hJs, q7⟩
    let A := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
    have hA : fF A (aMN p) := by
      rw [← hJs]
      exact (J.wY A).afb hJ
    have hmap : MapsTo A (aMN p) (aMN p) := by
      intro x hx
      exact ⟨hx.2, hx.1⟩
    refine ⟨F ∘ A, hF.comp hA hmap, ?_⟩
    intro z
    exact hvalue (eEC p z)
@[simp] theorem aGT.swap_map (M : aGT p K) (z : Square p) :
    M.swap.map z = M.map (eEC p z) := rfl
end PoincareMT.aY.aqa
end
section
open Set Geometry Topology wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Rect" => rectangle (4 * (8 : ℝ)) 1
theorem accD
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (b : C(Qd p × Icc (-r) r, E)) (hb : IsEmbedding b)
    (u : P2 → E) (hu : fF u (Icc 0 p ×ˢ Icc (-r) r))
    (hvalue : ∀ s : Icc 0 p, ∀ t : Icc (-r) r, u (s, t) = b ((s : ℝ), t)) :
    ∃ A : Ann ≃ₜ range b,
      A.f8 ∧ A.symm.f8 ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * (8 : ℝ))) (t : Icc (-1 : ℝ) 1),
        (A ⟨aen 8 (by norm_num) ((s : Circle), t),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ t⟩ : E) =
          b ((((32 : ℝ)⁻¹ * p * s : ℝ) : Qd p),
            ⟨r * (t : ℝ), by constructor <;> nlinarith [t.property.1, t.property.2]⟩)) ∧
      ∀ z : Ann,
        (A z : E) ∈ b '' {x | -r < (x.2 : ℝ) ∧ (x.2 : ℝ) < r} ↔
          -1 < depth 8 (z : P2) ∧ depth 8 (z : P2) < 1 := by
  classical
  let : Fact (0 < p) := ⟨hp⟩
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let scale := AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num) hp.ne'
  let C : P2 →ᴬ[ℝ] P2 :=
    (((32 : ℝ)⁻¹ * p) • (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
      (r • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)
  have hC (z : P2) : C z = ((32 : ℝ)⁻¹ * p * z.1, r * z.2) := rfl
  have hmaps : MapsTo C Rect (Icc 0 p ×ˢ Icc (-r) r) := by
    intro z hz
    change z ∈ Icc (0 : ℝ) (4 * (8 : ℝ)) ×ˢ Icc (-1 : ℝ) 1 at hz
    rw [hC]
    constructor
    · constructor <;> norm_num <;> nlinarith [hz.1.1, hz.1.2]
    · constructor <;> nlinarith [hz.2.1, hz.2.2]
  have aXy : fF C Rect := by
    obtain ⟨K, hK, hKs, _⟩ := cpr
      (L := 8) (d := 1) (by norm_num) (by norm_num)
    exact ⟨K, hK, hKs, K.wY C⟩
  let v := u ∘ C
  have hv : fF v Rect := hu.comp aXy hmaps
  have bvh (s : ℝ) (hs : s ∈ Icc 0 (4 * (8 : ℝ))) (t : Icc (-1 : ℝ) 1) :
      v (s, t) = b (scale (s : Circle),
        ⟨r * (t : ℝ), by constructor <;> nlinarith [t.property.1, t.property.2]⟩) := by
    have hm := hmaps (show (s, (t : ℝ)) ∈ Rect from ⟨hs, t.property⟩)
    have hv0 := hvalue ⟨(C (s, t)).1, hm.1⟩ ⟨(C (s, t)).2, hm.2⟩
    dsimp only [v, Function.comp_apply]
    rw [← Prod.eta (C (s, t))]
    rw [hv0]
    congr 2
    change (((32 : ℝ)⁻¹ * p * s : ℝ) : AddCircle p) =
      ((s * ((4 * (8 : ℝ))⁻¹ * p) : ℝ) : Qd p)
    congr 1
    ring
  have abD : ∀ x ∈ Rect, ∀ y ∈ Rect,
      v x = v y ↔ x.2 = y.2 ∧ (x.1 : Circle) = (y.1 : Circle) := by
    intro x hx y hy
    rw [bvh x.1 hx.1 ⟨x.2, hx.2⟩, bvh y.1 hy.1 ⟨y.2, hy.2⟩]
    constructor
    · intro heq
      have h := hb.injective heq
      exact ⟨mul_left_cancel₀ hr.ne' (congrArg (fun z => (z.2 : ℝ)) h),
        scale.injective (congrArg Prod.fst h)⟩
    · rintro ⟨ht, hs⟩
      congr 1
      exact Prod.ext (congrArg scale hs) (Subtype.ext (congrArg (fun t => r * t) ht))
  have himage : v '' Rect = range b := by
    ext y
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact ⟨_, (bvh s hs ⟨t, ht⟩).symm⟩
    · rintro ⟨⟨z, t⟩, rfl⟩
      let s := AddCircle.equivIco (4 * (8 : ℝ)) 0 (scale.symm z)
      have hs : (s : ℝ) ∈ Icc 0 (4 * (8 : ℝ)) := ⟨s.property.1, by simpa using s.property.2.le⟩
      have hsz : scale ((s : ℝ) : Circle) = z := by
        rw [show ((s : ℝ) : Circle) = scale.symm z from AddCircle.coe_equivIco,
          scale.apply_symm_apply]
      have ht : (t : ℝ) / r ∈ Icc (-1 : ℝ) 1 := by
        constructor
        · apply (le_div_iff₀ hr).mpr
          nlinarith [t.property.1]
        · apply (div_le_iff₀ hr).mpr
          nlinarith [t.property.2]
      refine ⟨((s : ℝ), (t : ℝ) / r), ⟨hs, ht⟩, ?_⟩
      rw [bvh (s : ℝ) hs ⟨(t : ℝ) / r, ht⟩, hsz]
      congr 2
      apply Subtype.ext
      exact mul_div_cancel₀ _ hr.ne'
  obtain ⟨A, hA, _, p8, hpoint⟩ := _root_.dO.df9
    (L := 8) (d := 1) (by norm_num) (by norm_num) v hv abD
  let A' := A.trans (Homeomorph.setCongr himage)
  have hA' : A'.f8 := hA.setCongr rfl himage
  refine ⟨A', hA', hA'.symm, ?_, ?_⟩
  · intro s hs t
    exact (p8 s hs t).trans ((bvh s hs t).trans (by
      congr 2
      change ((s * ((4 * (8 : ℝ))⁻¹ * p) : ℝ) : AddCircle p) =
        ((((32 : ℝ)⁻¹ * p * s : ℝ)) : Qd p)
      congr 1
      ring))
  · intro z
    obtain ⟨s, hs, hsz⟩ := a4R
      (L := 8) (d := 1) (by norm_num) (by norm_num) z
    have hd := arO.mp z.property
    have hz : (A' z : E) = b (scale (s : Circle),
        ⟨r * depth 8 (z : P2), by constructor <;> nlinarith [hd.1, hd.2]⟩) :=
      (hpoint                      z s hs hsz).trans (bvh s hs ⟨depth 8 (z : P2), hd⟩)
    rw [hz]
    constructor
    · rintro ⟨x, hx, heq⟩
      have ht := congrArg (fun y => (y.2 : ℝ)) (hb.injective heq)
      constructor <;> nlinarith [hx.1, hx.2]
    · intro hz
      exact ⟨_, ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩, rfl⟩
namespace aqa
theorem aGT.accE
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} (M : aGT p K)
    {r : ℝ} (hr : 0 < r) (oT : r < p / 2) :
    ∃ (h : (Qd p × Qd p) ≃ₜ K.space)
      (b : C(Qd p × Icc (-r) r, K.space))
      (A : Ann ≃ₜ range (fun z => (b z : E))),
      (∀ z : Square p, h (projection p z) = M.map z) ∧
      IsEmbedding b ∧
      (∀ z, b z = h (z.1, ((p / 2 + (z.2 : ℝ) : ℝ) : Qd p))) ∧
      A.f8 ∧ A.symm.f8 ∧
      IsOpen (b '' {z | (z.2 : ℝ) ∈ Ioo (-r) r}) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * (8 : ℝ))) (t : Icc (-1 : ℝ) 1),
        (A ⟨aen 8 (by norm_num) ((s : Circle), t),
          _root_.dO.ax1 (by norm_num) (by norm_num) _ t⟩ : E) =
          (b ((((32 : ℝ)⁻¹ * p * s : ℝ) : Qd p),
            ⟨r * (t : ℝ), by constructor <;> nlinarith [t.property.1, t.property.2]⟩) : E)) ∧
      (∀ z : Ann,
        (A z : E) ∈ (fun x => (b x : E)) '' {x | -r < (x.2 : ℝ) ∧ (x.2 : ℝ) < r} ↔
          -1 < depth 8 (z : P2) ∧ depth 8 (z : P2) < 1) ∧
      ∃ retract : C(K.space, Qd p), ∀ z, retract (b z) = z.1 := by
  obtain ⟨h, b, u, hval, hb, atC, hopen, hu, aw6, retract, eLm⟩ :=
    M.accF hr oT
  let bE : C(Qd p × Icc (-r) r, E) :=
    ⟨fun z => (b z : E), continuous_subtype_val.comp b.continuous⟩
  obtain ⟨A, hA, cJ3, p8, hinterior⟩ :=
    accD (Fact.out : (0 : ℝ) < p) hr bE
      (IsEmbedding.subtypeVal.comp hb) u hu aw6
  exact ⟨h, b, A, hval, hb, atC, hA, cJ3, hopen, p8, hinterior,
    retract, eLm⟩
end aqa
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
private noncomputable def m7q : (V1 × V2) ≃L[ℝ] W :=
  (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).prodCongr
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
noncomputable def bxL : (V1 × V2) ≃ᴬ[ℝ] W :=
  m7q.toContinuousAffineEquiv
noncomputable def ahR : V ≃ᴬ[ℝ] W :=
  ((ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin 2)
    (fun _ => ℝ)).trans m7q).toContinuousAffineEquiv
theorem gbW (x : V1) : ‖x 0‖ = ‖x‖ := by
  apply le_antisymm (norm_le_pi_norm x 0)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x 0))).mpr
  intro i
  fin_cases i
  exact le_rfl
theorem ei4 (x : V2) : ‖(x 0, x 1)‖ = ‖x‖ := by
  apply le_antisymm
  · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x 0, x 1))).mpr
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
theorem e4z (x : V) : ‖ahR x‖ = ‖x‖ := by
  apply le_antisymm
  · exact max_le (norm_le_pi_norm x (Sum.inl 0))
      (max_le (norm_le_pi_norm x (Sum.inr 0)) (norm_le_pi_norm x (Sum.inr 1)))
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (ahR x))).mpr
    intro i
    rcases i with i | i
    · fin_cases i
      exact le_max_left _ _
    · fin_cases i
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
def cdl : Set (V1 × V2) :=
  closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1
theorem m6g :
    ∃ K : SimplicialComplex ℝ (V1 × V2),
      K.faces.Finite ∧ K.space = cdl := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨I, hI, hIs, _⟩, _⟩, _⟩ :=
    (arl : c8 V1
      (closedBall (0 : V1) 1) (sphere (0 : V1) 1))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 V2
      (closedBall (0 : V2) 1) (sphere (0 : V2) 1))
  let S := B.aVZ (closedBall (0 : V2) 1)
  have hS : S.faces.Finite := B.a8i _ hB
  have hSs : S.space = sphere (0 : V2) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  obtain ⟨K, hK, hKs, _⟩ := I.bwJ S hI hS
  exact ⟨K, hK, by rw [hKs, hIs, hSs]; rfl⟩
private noncomputable def abSJ : (V1 × V2) ≃L[ℝ] W :=
  m7q.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) (3 / 2 : ℝ)
      (by norm_num)).toContinuousLinearEquiv)
noncomputable def btB : (V1 × V2) ≃ᴬ[ℝ] W :=
  abSJ.toContinuousAffineEquiv
noncomputable def cp0 : (ℝ × V2) ≃ᴬ[ℝ] W :=
  (((ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)).symm.prodCongr
    (ContinuousLinearEquiv.refl ℝ V2)).toContinuousAffineEquiv).trans btB
theorem abNn (x : ℝ × V2) :
    cp0 x = (x.1, (3 / 2 : ℝ) • (x.2 0, x.2 1)) := rfl
theorem m3H (x : cdl) :
    btB x ∈ bc7 ↔
      (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  have hn : ‖(x.val.2 0, x.val.2 1)‖ = 1 :=
    (ei4 x.val.2).trans (mem_sphere_zero_iff_norm.mp x.property.2)
  have hf : (3 / 2 : ℝ) • (x.val.2 0, x.val.2 1) ∈
      sphere (0 : ℝ × ℝ) (3 / 2) := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hn, mul_one]
  change (x.val.1 0 ∈ ({-1, 1} : Set ℝ) ∧
    (3 / 2 : ℝ) • (x.val.2 0, x.val.2 1) ∈ sphere (0 : ℝ × ℝ) (3 / 2)) ↔ _
  rw [and_iff_left hf, mem_sphere_zero_iff_norm, ← gbW,
    Real.norm_eq_abs]
  simp only [mem_insert_iff, mem_singleton_iff, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  exact or_comm
theorem rh9 :
    ∃ u : cdl ≃ₜ aNn,
      u.f8 ∧ ∀ x : cdl,
        (u x : W) = btB x := by
  have hmem (x : V1 × V2) :
      btB x ∈ aNn ↔ x ∈ cdl := by
    change (x.1 0 ∈ Icc (-1 : ℝ) 1 ∧
      (3 / 2 : ℝ) • (x.2 0, x.2 1) ∈ sphere (0 : ℝ × ℝ) (3 / 2)) ↔ _
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), ei4]
    change _ ↔ (x.1 ∈ closedBall (0 : V1) 1 ∧ x.2 ∈ sphere (0 : V2) 1)
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm, ← gbW,
      Real.norm_eq_abs]
    exact and_congr abs_le.symm (by constructor <;> intro h <;> nlinarith)
  have himage : btB '' cdl = aNn := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hmem x).mpr hx
    · intro y hy
      refine ⟨btB.symm y, ?_, btB.apply_symm_apply y⟩
      exact (hmem _).mp ((btB.apply_symm_apply y).symm ▸ hy)
  let u := (btB.toHomeomorph.image cdl).trans
    (Homeomorph.setCongr himage)
  obtain ⟨K, hK, hKs⟩ := m6g
  refine ⟨u, ⟨btB, ?_, fun _ => rfl⟩, fun _ => rfl⟩
  exact ⟨K, hK, hKs, K.wY btB.toContinuousAffineMap⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
structure dJN {B : Set W}
    (e : frontier atW ≃ₜ frontier (aCJ B)) where
  width : ℝ
  anr : 0 < width
  dXv : width ≤ 1 / 4
  map : (V2 × ℝ) → W
  afd : fF map (D2 ×ˢ Icc (-width) width)
  injective : InjOn map (D2 ×ˢ Icc (-width) width)
  inside : MapsTo map (D2 ×ˢ Icc (-width) width) (aCJ B)
  proper : ∀ x ∈ D2 ×ˢ Icc (-width) width,
    map x ∈ frontier (aCJ B) ↔ x.1 ∈ Q2
  arn : ∀ (x : Q2) (t : ℝ), t ∈ Icc (-width) width →
    ∀ hx : aK4 ((x : V2), t) ∈ frontier atW,
      map ((x : V2), t) = e ⟨aK4 ((x : V2), t), hx⟩
  m3v : IsOpen ((Subtype.val : aCJ B → W) ⁻¹'
    (map '' (D2 ×ˢ Ioo (-width) width)))
namespace dJN
variable {B : Set W} {e : frontier atW ≃ₜ frontier (aCJ B)}
  (P : dJN e)
def wR : Set W := P.map '' (D2 ×ˢ Icc (-(P.width / 2)) (P.width / 2))
def acw : Set W := P.map '' (D2 ×ˢ Ioo (-(P.width / 2)) (P.width / 2))
def agy : Set W := P.map '' (D2 ×ˢ ({-(P.width / 2), P.width / 2} : Set ℝ))
def vY : Set W := aCJ B \ P.acw
theorem a9y (hR : Qg (aCJ B)) :
    Qg P.vY ∧
      interior P.vY = interior (aCJ B) \ P.wR ∧
      frontier P.vY = (frontier (aCJ B) \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = aCJ B ∧
      (interior P.vY).Nonempty := by
  obtain ⟨hc, hi, hf, nZ, hcover, hne⟩ := abFc
    (by simp [Module.finrank_prod] : Module.finrank ℝ W = 3)
    hR.isClosed P.map P.anr P.afd P.injective P.inside P.m3v
  exact ⟨hR.of_isClosed_subset hc sdiff_subset, hi, hf, nZ, hcover, hne⟩
end dJN
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
theorem aqk.m4d
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    (hb : b.f8)
    (kZ : ∀ x : closedBall (0 : V2) 1,
      (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1) :
    Nonempty (bRe R b) := by
  let c : E ≃ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearEquiv.ofFinrankEq (by simp [h3, Module.finrank_prod])).toContinuousAffineEquiv
  obtain ⟨C⟩ := T.abGE hb kZ c
  obtain ⟨P⟩ := C.iWM h3 kZ
  obtain ⟨V⟩ := P.e3Z kZ
  exact V.m4d hb kZ
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (ℝ × ℝ)
local notation "W" => (ℝ × V2)
local notation "J" => Icc (-1 : ℝ) 1
local notation "Q" => sphere (0 : V2) 1
local notation "M" => (J × closedBall (0 : V2) (3 / 2))
def bwZ (K : Set W) : Set W := closure (aoP \ K)
theorem abMJ {B T K : Set W}
    (hB : c8 W B (T ∪ aV2))
    (hBL : B ⊆ aoP) (hT : IsClosed T)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x)
    (hK : Qg K) (hKB : K ⊆ B) (hKT : Disjoint K T)
    (rho : C(bwZ K, Q))
    (aec : ∀ (u : Q) (y : bwZ K),
      (y : W) = (-1, (3 / 2 : ℝ) • (u : V2)) → rho y = u) :
    aCJ B ⊆ bwZ K ∧
      ∃ r : C(bwZ K, aCJ B),
        ∀ x : bwZ K, (x : W) ∈ aCJ B → (r x : W) = x := by
  classical
  have bGO := hB.isCompact.isClosed
  have bLL := hB.bJ9 rfl
  have aCk := hB.aGR rfl
  obtain ⟨_, _, fwN⟩ := iYM
    bGO bLL hBL hT aCk kS apy
  have dG5 : IsClosed (aCJ B) := isClosed_closure
  have cok : IsClosed aoP := isClosed_Icc.prod isClosed_closedBall
  have csX : closure (interior aoP) = aoP := by
    rw [aoP, interior_prod_eq, interior_Icc,
      interior_closedBall _ (by norm_num), closure_prod_eq,
      closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), closure_ball _ (by norm_num)]
  have abY : aoP \ B ⊆ aCJ B := by
    intro x hx
    have an3 : x ∈ closure (interior aoP) := csX.symm ▸ hx.1
    have hxc : x ∈ closure (Bᶜ ∩ interior aoP) :=
      bGO.isOpen_compl.inter_closure ⟨hx.2, an3⟩
    have hsub : Bᶜ ∩ interior aoP ⊆ interior aoP \ B :=
      fun _ hy => ⟨hy.2, hy.1⟩
    exact closure_mono hsub hxc
  have hE0L : bwZ K ⊆ aoP :=
    closure_minimal sdiff_subset cok
  have gSK : aCJ B ⊆ bwZ K :=
    closure_mono (fun _ hx => ⟨interior_subset hx.1, fun hk => hx.2 (hKB hk)⟩)
  have hTE : T ⊆ aCJ B :=
    fun _ hx => dG5.frontier_subset (fwN.symm ▸ Or.inl hx)
  have hEB : aCJ B ∩ B ⊆ T := by
    have hout : aCJ B ⊆ (interior B)ᶜ :=
      closure_minimal (fun _ hx hy => hx.2 (interior_subset hy)) isOpen_interior.isClosed_compl
    have kfC : interior (aCJ B) ⊆ Bᶜ := by
      have h := interior_mono hout
      rwa [interior_compl, bLL] at h
    intro x hx
    have hxf : x ∈ frontier (aCJ B) :=
      ⟨subset_closure hx.1, fun hi => kfC hi hx.2⟩
    rcases fwN ▸ hxf with hxT | xQ
    · exact hxT
    · have hc : x ∈ aV2 := kS ▸ ⟨hx.2, xQ.1⟩
      have hv : ‖x.2‖ = (3 / 2 : ℝ) :=
        le_antisymm (mem_closedBall_zero_iff.mp hc.2) xQ.2
      have hr : x ∈ bc7 := ⟨hc.1, mem_sphere_zero_iff_norm.mpr hv⟩
      exact (apy.symm ▸ hr).1
  obtain ⟨phi, _, _, hcap, ahi⟩ := rkh hB tau kB apy hfix
  let fxP := Homeomorph.Set.prod J (closedBall (0 : V2) (3 / 2))
  let P : M ≃ₜ B := fxP.symm.trans phi
  let kof : Set M := {x | (P x : W) ∈ K}
  have eQm : Qg kof :=
    (hK.isClosed.preimage (continuous_subtype_val.comp P.continuous)).isCompact
  have n95 (x : M) (hx : x ∈ kof) : ‖(x.2 : V2)‖ < (3 / 2 : ℝ) := by
    have hle := mem_closedBall_zero_iff.mp x.2.property
    apply lt_of_le_of_ne hle
    intro heq
    have hxI : (fxP.symm x : W) ∈ aNn :=
      ⟨x.1.property, mem_sphere_zero_iff_norm.mpr heq⟩
    have hxT : (P x : W) ∈ T := (ahi (fxP.symm x)).mp hxI
    exact Set.disjoint_left.mp hKT hx hxT
  let V : Set M := {x | (P x : W) ∉ bwZ K}
  have hVK : V ⊆ kof := by
    intro x hx
    by_contra hxK
    apply hx
    exact subset_closure ⟨hBL (P x).property, hxK⟩
  have a5u (x : (Vᶜ : Set M)) : (P x : W) ∈ bwZ K :=
    not_not.mp x.property
  let physical : C(↥(Vᶜ : Set M), bwZ K) :=
    ⟨fun x => ⟨P x, a5u x⟩,
      ((continuous_subtype_val.comp P.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have abNY (u : Q) (x : (Vᶜ : Set M))
      (hs : (((x : M).1 : J) : ℝ) = -1)
      (hv : ((x : M).2 : V2) = (3 / 2 : ℝ) • (u : V2)) :
      (rho.comp physical) x = u := by
    apply aec u (physical x)
    have hc : (fxP.symm (x : M) : W) ∈ aV2 :=
      ⟨by change (((x : M).1 : J) : ℝ) ∈ ({-1, 1} : Set ℝ); simp [hs],
        (x : M).2.property⟩
    have hval := hcap ⟨fxP.symm (x : M), hc⟩ (fxP.symm (x : M)).property
    change (P (x : M) : W) = (-1, (3 / 2 : ℝ) • (u : V2))
    exact hval.trans (Prod.ext hs hv)
  obtain ⟨rp, hrp⟩ := qVj
    (by norm_num : (0 : ℝ) < 3 / 2) kof V eQm hVK n95
      (rho.comp physical) abNY
  have hnorm (u : Q) : ‖(u : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have eEf (u : Q) : ‖(3 / 2 : ℝ) • (u : V2)‖ = (3 / 2 : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      hnorm, mul_one]
  let inc : C(J × Q, M) :=
    ⟨fun z => (z.1, ⟨(3 / 2 : ℝ) • (z.2 : V2),
      mem_closedBall_zero_iff.mpr (eEf z.2).le⟩), by fun_prop⟩
  have ayS (z : J × Q) : (P (inc z) : W) ∈ T :=
    (ahi (fxP.symm (inc z))).mp
      ⟨z.1.property, mem_sphere_zero_iff_norm.mpr (eEf z.2)⟩
  let arn : C(J × Q, aCJ B) :=
    ⟨fun z => ⟨P (inc z), hTE (ayS z)⟩,
      ((continuous_subtype_val.comp P.continuous).comp inc.continuous).subtype_mk _⟩
  let s : Set (bwZ K) := Subtype.val ⁻¹' aCJ B
  let t : Set (bwZ K) := Subtype.val ⁻¹' B
  let toB : C(t, B) := ⟨fun x => ⟨((x : bwZ K) : W), x.property⟩, by fun_prop⟩
  let kog : C(t, M) := (⟨P.symm, P.symm.continuous⟩ : C(B, M)).comp toB
  have hpull (x : t) : kog x ∈ Vᶜ := by
    change ¬ (P (P.symm (toB x)) : W) ∉ bwZ K
    rw [P.apply_symm_apply]
    exact not_not.mpr (x : bwZ K).property
  let pull : C(t, ↥(Vᶜ : Set M)) := ⟨fun x => ⟨kog x, hpull x⟩,
    kog.continuous.subtype_mk _⟩
  let g : C(t, aCJ B) := arn.comp (rp.comp pull)
  have a5W (x : t) (hx : ((x : bwZ K) : W) ∈ aCJ B) :
      (g x : W) = ((x : bwZ K) : W) := by
    let m : M := kog x
    have hmT : (P m : W) ∈ T := by
      change (P (P.symm (toB x)) : W) ∈ T
      rw [P.apply_symm_apply]
      exact hEB ⟨hx, x.property⟩
    have hmI := (ahi (fxP.symm m)).mpr hmT
    have abNZ : ‖(m.2 : V2)‖ = (3 / 2 : ℝ) := mem_sphere_zero_iff_norm.mp hmI.2
    let u : Q := ⟨(3 / 2 : ℝ)⁻¹ • (m.2 : V2), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abNZ]
      norm_num)⟩
    have hRu : (3 / 2 : ℝ) • (u : V2) = (m.2 : V2) := by
      change (3 / 2 : ℝ) • ((3 / 2 : ℝ)⁻¹ • (m.2 : V2)) = (m.2 : V2)
      rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0), one_smul]
    have hr := hrp m.1 u (pull x) rfl hRu.symm
    have hinc : inc (m.1, u) = m := Prod.ext rfl (Subtype.ext hRu)
    change (P (inc (rp (pull x))) : W) = ((x : bwZ K) : W)
    rw [hr, hinc]
    change (P (P.symm (toB x)) : W) = (toB x : W)
    exact congrArg Subtype.val (P.apply_symm_apply (toB x))
  have hcover : s ∪ t = univ := by
    ext x
    apply iff_true_intro
    by_cases hxB : (x : W) ∈ B
    · exact Or.inr hxB
    · exact Or.inl (abY ⟨hE0L x.property, hxB⟩)
  let f : C(s, aCJ B) :=
    ⟨fun x => ⟨((x : bwZ K) : W), x.property⟩, by fun_prop⟩
  obtain ⟨r, hleft, _⟩ := e1k s t
    (dG5.preimage continuous_subtype_val) (bGO.preimage continuous_subtype_val)
    hcover f g (by
      intro x hxs hxt
      apply Subtype.ext
      exact (a5W ⟨x, hxt⟩ hxs).symm)
  refine ⟨gSK, r, ?_⟩
  intro x hx
  exact congrArg Subtype.val (hleft ⟨x, hx⟩)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "W" => (ℝ × (ℝ × ℝ))
private theorem abKj :
    bRd ∩ atW = aNn ∧
      bRd ∪ atW = aoP := by
  constructor
  · ext x
    simp only [bRd, atW, aNn, mem_inter_iff,
      mem_prod, mem_preimage, mem_Icc, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨hs, hn⟩, ⟨_, hlo, _⟩⟩
      exact ⟨hs, le_antisymm hn hlo⟩
    · rintro ⟨hs, hn⟩
      exact ⟨⟨hs, hn.le⟩, ⟨hs, hn.ge, by linarith⟩⟩
  · ext x
    simp only [bRd, atW, aoP, mem_union,
      mem_prod, mem_preimage, mem_Icc, mem_closedBall_zero_iff]
    constructor
    · rintro (⟨hs, hn⟩ | ⟨hs, _, hn⟩)
      · exact ⟨hs, by linarith⟩
      · exact ⟨hs, hn⟩
    · rintro ⟨hs, hn⟩
      by_cases h : ‖x.2‖ ≤ (3 / 2 : ℝ)
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, (lt_of_not_ge h).le, hn⟩
private theorem abKk :
    frontier aoP ⊆ aV2 ∪ cE4 := by
  intro x hx
  by_cases hn : (3 / 2 : ℝ) ≤ ‖x.2‖
  · exact Or.inr ⟨hx, hn⟩
  have hL : IsClosed aoP := isClosed_Icc.prod isClosed_closedBall
  have hxL := hL.frontier_subset hx
  have hs : x.1 = -1 ∨ x.1 = 1 := by
    by_contra h
    push Not at h
    apply hx.2
    rw [aoP, interior_prod_eq, interior_Icc,
      interior_closedBall _ (by norm_num)]
    exact ⟨⟨lt_of_le_of_ne hxL.1.1 (Ne.symm h.1),
      lt_of_le_of_ne hxL.1.2 h.2⟩, mem_ball_zero_iff.mpr (by linarith)⟩
  exact Or.inl ⟨by simpa only [mem_insert_iff, mem_singleton_iff] using hs,
    mem_closedBall_zero_iff.mpr (lt_of_not_ge hn).le⟩
private theorem abKl {B T : Set W}
    (hB : c8 W B (T ∪ aV2))
    (hBL : B ⊆ aoP) (hT : IsClosed T)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7) :
    B ∩ aCJ B = T ∧ B ∪ aCJ B = aoP := by
  have hBc := hB.isCompact.isClosed
  have hreg := hB.bJ9 rfl
  have cW := hB.aGR rfl
  obtain ⟨_, _, hEf⟩ := iYM hBc hreg hBL hT cW kS apy
  have hL : IsClosed aoP := isClosed_Icc.prod isClosed_closedBall
  have hEL : aCJ B ⊆ aoP :=
    closure_minimal (fun _ hx => interior_subset hx.1) hL
  have hEB : aCJ B ⊆ (interior B)ᶜ :=
    closure_minimal (fun _ hx hy => hx.2 (interior_subset hy)) isOpen_interior.isClosed_compl
  have hiEB : interior (aCJ B) ⊆ Bᶜ := by
    have h := interior_mono hEB
    rwa [interior_compl, hreg] at h
  constructor
  · ext x
    constructor
    · intro hx
      have hxf : x ∈ frontier (aCJ B) :=
        ⟨subset_closure hx.2, fun hi => hiEB hi hx.1⟩
      rcases hEf.subset hxf with hxT | xQ
      · exact hxT
      · have hc := kS.subset ⟨hx.1, xQ.1⟩
        have hn : ‖x.2‖ = (3 / 2 : ℝ) :=
          le_antisymm (mem_closedBall_zero_iff.mp hc.2) xQ.2
        exact (apy.symm.subset ⟨hc.1, mem_sphere_zero_iff_norm.mpr hn⟩).1
    · intro hx
      exact ⟨hB.1 (Or.inl hx), isClosed_closure.frontier_subset (hEf.symm.subset (Or.inl hx))⟩
  · apply Subset.antisymm (union_subset hBL hEL)
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · right
      have l7 : closure (interior aoP) = aoP := by
        rw [aoP, interior_prod_eq, interior_Icc,
          interior_closedBall _ (by norm_num), closure_prod_eq,
          closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), closure_ball _ (by norm_num)]
      have h := hBc.isOpen_compl.inter_closure ⟨hxB, l7.symm.subset hx⟩
      exact closure_mono
        (show Bᶜ ∩ interior aoP ⊆ interior aoP \ B from
          fun _ hy => ⟨hy.2, hy.1⟩) h
theorem abIT {B T : Set W}
    (hB : c8 W B (T ∪ aV2))
    (hBL : B ⊆ aoP) (hT : IsClosed T)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x)
    (H : atW ≃ₜ aCJ B) (hH : H.f8)
    (abKn : ∀ (x : aNn) (hx : (x : W) ∈ atW),
      (H ⟨x, hx⟩ : W) = tau x)
    (klk : ∀ (x : cE4) (hx : (x : W) ∈ atW),
      (H ⟨x, hx⟩ : W) = x) :
    ∃ Q : W ≃ₜ W, fF Q aoP ∧
      Q '' bRd = B ∧ EqOn Q id (interior aoP)ᶜ := by
  obtain ⟨hMS, dmk⟩ := abKj
  obtain ⟨hBE, gcj⟩ := abKl hB hBL hT kS apy
  obtain ⟨phi, jw, abKo, abKp, eLV⟩ :=
    rkh hB tau kB apy hfix
  have hover (x : bRd) : (x : W) ∈ atW ↔
      (phi x : W) ∈ aCJ B := by
    have hs : (x : W) ∈ atW ↔ (x : W) ∈ aNn := by
      rw [← hMS]
      exact (and_iff_right x.property).symm
    have ht : (phi x : W) ∈ T ↔ (phi x : W) ∈ aCJ B := by
      rw [← hBE]
      exact and_iff_right (phi x).property
    exact hs.trans ((eLV x).trans ht)
  have hagree (x : W) (hxM : x ∈ bRd) (hxS : x ∈ atW) :
      (phi ⟨x, hxM⟩ : W) = H ⟨x, hxS⟩ := by
    have hxI := hMS.subset ⟨hxM, hxS⟩
    exact (abKo ⟨x, hxI⟩ hxM).trans (abKn ⟨x, hxI⟩ hxS).symm
  obtain ⟨G, hG, hGM, hGS⟩ := Homeomorph.a8h phi H jw hH hover hagree
  let F : aoP ≃ₜ aoP :=
    (Homeomorph.setCongr dmk.symm).trans (G.trans (Homeomorph.setCongr gcj))
  have hF : F.f8 := hG.setCongr dmk gcj
  have hFM (x : bRd) :
      (F ⟨x, dmk.subset (Or.inl x.property)⟩ : W) = phi x := hGM x
  have hFS (x : atW) :
      (F ⟨x, dmk.subset (Or.inr x.property)⟩ : W) = H x := hGS x
  have arE (x : aoP) (hx : (x : W) ∈ frontier aoP) : F x = x := by
    apply Subtype.ext
    rcases abKk hx with hxC | xQ
    · have hs : x.val.1 ∈ Icc (-1 : ℝ) 1 := x.property.1
      have hxM : (x : W) ∈ bRd := ⟨hs, hxC.2⟩
      exact (hFM ⟨x, hxM⟩).trans (abKp ⟨x, hxC⟩ hxM)
    · have hxf : (x : W) ∈ frontier atW := gcc.symm.subset (Or.inr xQ)
      have hxS : (x : W) ∈ atW :=
        (isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm)).frontier_subset hxf
      exact (hFS ⟨x, hxS⟩).trans (klk ⟨x, xQ⟩ hxS)
  have hL : IsClosed aoP := isClosed_Icc.prod isClosed_closedBall
  let Q := F.aY7 hL arE
  have hQM (x : bRd) : Q x = (phi x : W) :=
    (F.bBo hL arE (dmk.subset (Or.inl x.property))).trans (hFM x)
  refine ⟨Q, ?_, ?_, fun _ hx => F.kgE hL arE hx⟩
  · obtain ⟨f, hf, hFf⟩ := hF
    exact hf.congr fun x hx => (hFf ⟨x, hx⟩).symm.trans
      (F.bBo hL arE hx).symm
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hQM ⟨x, hx⟩]
      exact (phi ⟨x, hx⟩).property
    · intro y hy
      let x := phi.symm ⟨y, hy⟩
      exact ⟨x, x.property, (hQM x).trans (congrArg Subtype.val (phi.apply_symm_apply ⟨y, hy⟩))⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "Q" => sphere (0 : V2) 1
local notation "C14" => AddCircle (4 * (7 / 2 : ℝ))
private theorem iZd (x : V2) :
    x ∈ Q ↔ (x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1) ∧
      ¬(x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1) := by
  have hle : ‖x‖ ≤ 1 ↔ x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    simp only [Fin.forall_fin_two, Real.norm_eq_abs, abs_le, mem_Icc]
  have hlt : ‖x‖ < 1 ↔ x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 := by
    rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
    simp only [Fin.forall_fin_two, Real.norm_eq_abs, abs_lt, mem_Ioo]
  rw [mem_sphere_zero_iff_norm, ← hle, ← hlt]
  exact ⟨fun h => ⟨h.le, not_lt_of_ge h.ge⟩,
    fun h => le_antisymm h.1 (le_of_not_gt h.2)⟩
private theorem rlE (y : W) :
    y ∈ frontier atW ↔
      (y.1 ∈ Icc (-1 : ℝ) 1 ∧ ‖y.2‖ ∈ Icc (3 / 2 : ℝ) 2) ∧
      ¬(y.1 ∈ Ioo (-1 : ℝ) 1 ∧ ‖y.2‖ ∈ Ioo (3 / 2 : ℝ) 2) := by
  have hrep : ((norm : (ℝ × ℝ) → ℝ) ⁻¹' Icc (3 / 2) 2) =
      closedBall 0 2 ∩ (ball 0 (3 / 2))ᶜ := by
    ext v
    simp only [mem_preimage, mem_Icc, mem_inter_iff, mem_compl_iff,
      mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact and_comm
  have hi : interior atW =
      Ioo (-1) 1 ×ˢ ((norm : (ℝ × ℝ) → ℝ) ⁻¹' Ioo (3 / 2) 2) := by
    rw [atW, interior_prod_eq, interior_Icc, hrep, interior_inter,
      interior_closedBall _ (by norm_num), interior_compl,
      closure_ball _ (by norm_num)]
    congr 1
    ext v
    simp only [mem_inter_iff, mem_compl_iff, mem_ball_zero_iff,
      mem_closedBall_zero_iff, not_le, mem_preimage, mem_Ioo]
    exact and_comm
  have hc : IsClosed atW :=
    isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm)
  rw [frontier, hc.closure_eq, hi]
  rfl
private theorem abOk {x : V2} (hx : x 1 ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ‖(aK4 (x, t)).2‖ = 7 / 4 + x 1 / 4 := by
  have hw : 4 * |-(x 1) / 4| < (7 / 2 : ℝ) := by
    have h : |-(x 1) / 4| ≤ (1 / 4 : ℝ) :=
      abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    linarith
  have hd := wZ.bpu
    (by norm_num : (0 : ℝ) < 7 / 2) hw (t : C14)
  have he : (aK4 (x, t)).2 + ((7 / 4 : ℝ), (7 / 4 : ℝ)) =
      wZ.aen (7 / 2) (by norm_num) ((t : C14), -x 1 / 4) := by
    change -((7 / 4 : ℝ), (7 / 4 : ℝ)) + _ + _ = _
    abel
  have h := iZa (aK4 (x, t)).2
  rw [he, hd] at h
  linarith
private theorem rlF {x : V2}
    (hx : x 1 ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    aK4 (x, t) ∈ frontier atW ↔ x ∈ Q := by
  rw [rlE, abOk hx, iZd]
  change ((x 0 ∈ Icc (-1 : ℝ) 1 ∧
      7 / 4 + x 1 / 4 ∈ Icc (3 / 2 : ℝ) 2) ∧
      ¬(x 0 ∈ Ioo (-1 : ℝ) 1 ∧ 7 / 4 + x 1 / 4 ∈ Ioo (3 / 2 : ℝ) 2)) ↔ _
  have hr : 7 / 4 + x 1 / 4 ∈ Icc (3 / 2 : ℝ) 2 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hri : 7 / 4 + x 1 / 4 ∈ Ioo (3 / 2 : ℝ) 2 ↔
      x 1 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hri]
  exact ⟨fun h => ⟨⟨h.1.1, hx⟩, h.2⟩, fun h => ⟨⟨h.1.1, hr⟩, h.2⟩⟩
private theorem m6r {x y : V2 × ℝ} (hx : x.1 ∈ Q) (hy : y.1 ∈ Q) :
    aK4 x = aK4 y ↔
      x.1 = y.1 ∧ (x.2 : C14) = (y.2 : C14) := by
  constructor
  · intro h
    have hx1 := ((iZd x.1).mp hx).1.2
    have hy1 := ((iZd y.1).mp hy).1.2
    have hxd : -x.1 1 / 4 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨by linarith [hx1.2], by linarith [hx1.1]⟩
    have hyd : -y.1 1 / 4 ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨by linarith [hy1.2], by linarith [hy1.1]⟩
    have h0 : x.1 0 = y.1 0 := congrArg Prod.fst h
    have hf := congrArg Prod.snd h
    change -((7 / 4 : ℝ), (7 / 4 : ℝ)) + _ =
      -((7 / 4 : ℝ), (7 / 4 : ℝ)) + _ at hf
    have hh : ((x.2 : C14), (⟨-x.1 1 / 4, hxd⟩ : Icc (-(1 / 4 : ℝ)) (1 / 4))) =
        ((y.2 : C14), (⟨-y.1 1 / 4, hyd⟩ : Icc (-(1 / 4 : ℝ)) (1 / 4))) :=
      wZ.cVJ (by norm_num : (0 : ℝ) < 7 / 2)
        (by norm_num : 4 * (1 / 4 : ℝ) < 7 / 2) (add_left_cancel hf)
    have h1 := congrArg (fun p : C14 × Icc (-(1 / 4 : ℝ)) (1 / 4) => (p.2 : ℝ)) hh
    refine ⟨?_, congrArg Prod.fst hh⟩
    ext i
    fin_cases i
    · exact h0
    · change x.1 1 = y.1 1
      change -x.1 1 / 4 = -y.1 1 / 4 at h1
      linarith
  · rintro ⟨hxy, ht⟩
    simp only [aK4, hxy, ht]
private theorem abOl {y : W} (hy : y ∈ frontier atW) :
    ∃ x ∈ Q, ∃ t ∈ Ico (0 : ℝ) 14, aK4 (x, t) = y := by
  let : Fact (0 < 4 * (7 / 2 : ℝ)) := ⟨by norm_num⟩
  have hyr := ((rlE y).mp hy).1.2
  have hrange : y.2 + ((7 / 4 : ℝ), (7 / 4 : ℝ)) ∈
      wZ.m9 (7 / 2) (1 / 4) := by
    rw [wZ.arO, iZa]
    constructor <;> linarith [hyr.1, hyr.2]
  rw [← wZ.gXs
    (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : 4 * (1 / 4 : ℝ) < 7 / 2)] at hrange
  obtain ⟨⟨z, d⟩, hzd⟩ := hrange
  change wZ.aen (7 / 2) (by norm_num) (z, (d : ℝ)) =
    y.2 + ((7 / 4 : ℝ), (7 / 4 : ℝ)) at hzd
  let t : ℝ := AddCircle.equivIco (4 * (7 / 2 : ℝ)) 0 z
  have ht : t ∈ Ico (0 : ℝ) 14 := by
    simpa only [zero_add, show 4 * (7 / 2 : ℝ) = 14 by norm_num] using
      (AddCircle.equivIco                               (4 * (7 / 2 : ℝ)) 0 z).property
  have a2E : (t : C14) = z := AddCircle.coe_equivIco
  let x : V2 := ![y.1, -4 * (d : ℝ)]
  have hx1 : x 1 ∈ Icc (-1 : ℝ) 1 := by
    change -4 * (d : ℝ) ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith [d.property.1, d.property.2]
  have hxy : aK4 (x, t) = y := by
    change (y.1, -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
      wZ.aen (7 / 2) (by norm_num)
        ((t : C14), -(-4 * (d : ℝ)) / 4)) = y
    rw [a2E, show -(-4 * (d : ℝ)) / 4 = d by ring, hzd]
    apply Prod.ext
    · rfl
    · change -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
        (y.2 + ((7 / 4 : ℝ), (7 / 4 : ℝ))) = y.2
      abel
  exact ⟨x, (rlF hx1 t).mp (by rwa [hxy]), t, ht, hxy⟩
private theorem abOm {a b : ℝ} (hab : a < b) :
    fF aK4 (Q ×ˢ Icc a b) := by
  have hq : fF (id : V2 → V2) Q := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      arl (ι := Fin 2)
    let J := K.aVZ (closedBall (0 : V2) 1)
    have hJ := K.a8i (closedBall (0 : V2) 1) hK
    have hJs := K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs
    rw [frontier_closedBall _ one_ne_zero] at hJs
    exact ⟨J, hJ, hJs, J.wY (ContinuousAffineMap.id ℝ V2)⟩
  have hi : fF (id : ℝ → ℝ) (Icc a b) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      aa2 hab
    exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  obtain ⟨K, hK, hKs, _⟩ := hq.prodMap hi
  let s (i : Fin 2) : (V2 × ℝ) →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj i : V2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ V2 ℝ)).toContinuousAffineMap
  let t : (V2 × ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap
  let g := t.prod ((-(1 / 4 : ℝ)) • s 1)
  have hg : fF g (Q ×ˢ Icc a b) :=
    ⟨K, hK, hKs, K.wY g⟩
  have hs : fF (s 0) (Q ×ˢ Icc a b) :=
    ⟨K, hK, hKs, K.wY (s 0)⟩
  have hlocal := wZ.gce
    (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : 4 * (1 / 2 : ℝ) < 7 / 2)
  have hcomp := hlocal.afH hg (by
    intro p hp
    have hx := ((iZd p.1).mp hp.1).1.2
    refine ⟨mem_univ _, ?_⟩
    change -(1 / 4 : ℝ) * p.1 1 ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
    constructor <;> linarith [hx.1, hx.2])
  let shift := (ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ)
    (-((7 / 4 : ℝ), (7 / 4 : ℝ)))).toContinuousAffineMap
  apply (hs.prod_mk (hcomp.postcomp shift)).congr
  intro p _
  change (p.1 0, -((7 / 4 : ℝ), (7 / 4 : ℝ)) +
    wZ.aen (7 / 2) (by norm_num)
      ((p.2 : C14), -(1 / 4 : ℝ) * p.1 1)) = _
  rw [show -(1 / 4 : ℝ) * p.1 1 = -p.1 1 / 4 by ring]
  rfl
theorem rkO (x : V2) (delta : ℝ) :
    aK4 (x, 14 - delta) =
      aK4 (x, -delta) := by
  have h : ((14 - delta : ℝ) : C14) = ((-delta : ℝ) : C14) := by
    rw [show (14 - delta : ℝ) = -delta + 4 * (7 / 2 : ℝ) by ring]
    exact AddCircle.coe_add_period _ _
  simp only [aK4, h]
theorem rkA {delta : ℝ} (hdelta : 0 < delta)
    (cQ : delta ≤ (1 / 4 : ℝ)) :
    ∃ a : (Q ×ˢ Icc delta (14 - delta)) ≃ₜ
        (frontier atW \
          (aK4 '' (Q ×ˢ Ioo (-delta) delta)) : Set W),
      a.f8 ∧
      (∀ p : (Q ×ˢ Icc delta (14 - delta) : Set (V2 × ℝ)),
        (a p : W) = aK4 p) ∧
      (∀ x : Q, ∀ hx : ((x : V2), delta) ∈ Q ×ˢ Icc delta (14 - delta),
        (a ⟨((x : V2), delta), hx⟩ : W) = aK4 (x, delta)) ∧
      ∀ x : Q, ∀ hx : ((x : V2), 14 - delta) ∈ Q ×ˢ Icc delta (14 - delta),
        (a ⟨((x : V2), 14 - delta), hx⟩ : W) = aK4 (x, -delta) := by
  let : Fact (0 < 4 * (7 / 2 : ℝ)) := ⟨by norm_num⟩
  have oT : delta < 14 - delta := by linarith
  let R := Q ×ˢ Icc delta (14 - delta)
  let U := aK4 '' (Q ×ˢ Ioo (-delta) delta)
  have hinj : InjOn aK4 R := by
    intro p hp q hq he
    obtain ⟨hx, ht⟩ := (m6r hp.1 hq.1).mp he
    have hpI : p.2 ∈ Ico delta (delta + 4 * (7 / 2 : ℝ)) :=
      ⟨hp.2.1, by linarith [hp.2.2]⟩
    have hqI : q.2 ∈ Ico delta (delta + 4 * (7 / 2 : ℝ)) :=
      ⟨hq.2.1, by linarith [hq.2.2]⟩
    exact Prod.ext hx ((AddCircle.coe_eq_coe_iff_of_mem_Ico hpI hqI).mp ht)
  have himage : aK4 '' R = frontier atW \ U := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hxp := ((iZd p.1).mp hp.1).1.2
      refine ⟨(rlF hxp p.2).mpr hp.1, ?_⟩
      rintro ⟨q, hq, he⟩
      have ht := ((m6r hq.1 hp.1).mp he).2
      have hqI : q.2 ∈ Ioc (-delta) (-delta + 4 * (7 / 2 : ℝ)) :=
        ⟨hq.2.1, by linarith [hq.2.2]⟩
      have hpI : p.2 ∈ Ioc (-delta) (-delta + 4 * (7 / 2 : ℝ)) :=
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ioc hqI hpI).mp ht
      linarith [hq.2.2, hp.2.1]
    · rintro ⟨hy, hnot⟩
      obtain ⟨x, hx, t, ht, hxt⟩ := abOl hy
      have hlo : delta ≤ t := by
        by_contra h
        exact hnot ⟨(x, t), ⟨hx, by constructor <;> linarith [ht.1]⟩, hxt⟩
      have hhi : t ≤ 14 - delta := by
        by_contra h
        have he : aK4 (x, t - 14) =
            aK4 (x, t) := by
          apply (m6r hx hx).mpr
          refine ⟨rfl, ?_⟩
          rw [show (t - 14 : ℝ) = t - 4 * (7 / 2 : ℝ) by ring,
            AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        exact hnot ⟨(x, t - 14), ⟨hx, by constructor <;> linarith [ht.2]⟩,
          he.trans hxt⟩
      exact ⟨(x, t), ⟨hx, hlo, hhi⟩, hxt⟩
  have hPL := abOm oT
  obtain ⟨e, _, heval⟩ := hPL.akI hinj
  let a := e.trans (Homeomorph.setCongr himage)
  have axv (p : R) : (a p : W) = aK4 p := heval p
  refine ⟨a, ⟨aK4, hPL, axv⟩, axv, ?_, ?_⟩
  · intro x hx
    exact axv ⟨((x : V2), delta), hx⟩
  · intro x hx
    exact (axv ⟨((x : V2), 14 - delta), hx⟩).trans
      (rkO x delta)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem iYc {width : ℝ}
    (oT : 0 < width) (cQ : width ≤ (1 / 4 : ℝ)) :
    fF aK4 (D2 ×ˢ Icc (-width) width) ∧
      InjOn aK4 (D2 ×ˢ Icc (-width) width) ∧
      MapsTo aK4 (D2 ×ˢ Icc (-width) width) atW ∧
      (∀ p ∈ D2 ×ˢ Icc (-width) width,
        aK4 p ∈ frontier atW ↔ p.1 ∈ Q2) ∧
      IsOpen ((Subtype.val : atW → W) ⁻¹'
        (aK4 '' (D2 ×ˢ Ioo (-width) width))) ∧
      ∀ x ∈ D2, aK4 (x, 0) =
        (x 0, (-((x 1 + 7) / 4), -((x 1 + 7) / 4))) := by
  obtain ⟨H, anh, abo, apQ, himage, hzero⟩ :=
    abLG
  have hsource : D2 ×ˢ Icc (-width) width ⊆ H.source := by
    intro p hp
    exact abo ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have cW : H.IsImage (Q2 ×ˢ (univ : Set ℝ)) (frontier atW) := by
    simpa only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero] using himage.frontier
  have hball := (arl (ι := Fin 2)).prod
    (aa2 (show -width < width by linarith))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hPL : fF H (D2 ×ˢ Icc (-width) width) := by
    rw [← hKs]
    exact apQ.afb K hK (hKs.subset.trans hsource)
  have hopen : IsOpen ((Subtype.val : atW → W) ⁻¹'
      (H '' (D2 ×ˢ Ioo (-width) width))) := by
    let U : Set W := H.target ∩ H.symm ⁻¹' (univ ×ˢ Ioo (-width) width)
    have hU : IsOpen U := H.isOpen_inter_preimage_symm (isOpen_univ.prod isOpen_Ioo)
    have heq : H '' (D2 ×ˢ Ioo (-width) width) = atW ∩ U := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hpS := hsource ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
        refine ⟨(himage.apply_mem_iff hpS).mpr ⟨hp.1, mem_univ _⟩,
          H.map_source hpS, ?_⟩
        change H.symm (H p) ∈ univ ×ˢ Ioo (-width) width
        rw [H.left_inv hpS]
        exact ⟨mem_univ _, hp.2⟩
      · rintro ⟨hy, hyT, hyw⟩
        have hpS := H.map_target hyT
        have hpD := (himage.apply_mem_iff hpS).mp (by rwa [H.right_inv hyT])
        exact ⟨H.symm y, ⟨hpD.1, hyw.2⟩, H.right_inv hyT⟩
    have heq' : (Subtype.val : atW → W) ⁻¹'
        (H '' (D2 ×ˢ Ioo (-width) width)) =
        (Subtype.val : atW → W) ⁻¹' U := by
      ext y
      rw [heq]
      exact and_iff_right y.property
    rw [heq']
    exact hU.preimage continuous_subtype_val
  rw [← anh]
  refine ⟨hPL, H.injOn.mono hsource, ?_, ?_, hopen, hzero⟩
  · intro p hp
    exact (himage.apply_mem_iff (hsource hp)).mpr ⟨hp.1, mem_univ _⟩
  · intro p hp
    exact (cW.apply_mem_iff (hsource hp)).trans (and_iff_left (mem_univ p.2))
end PoincareMT.aY.afP
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem abIV (ell : V3 →ᴬ[ℝ] ℝ)
    (hell : ell.toAffineMap.linear ≠ 0) :
    ∃ a : V3 ≃ᴬ[ℝ] V3, ∀ x, a x 0 = ell x := by
  exact rjt ell hell
variable {X α : Type*} [Qb X] [T2Space X]
  {U : TopologicalSpace.Opens X} {H : Set X}
  {e : α → Qa U V3} {K S : Set U}
local notation "R" => ((Subtype.val : U → X) ⁻¹' H)
theorem j3.abIW
    (brown : dhy)
    (hH : Qg H) (hHU : frontier H ⊆ (U : Set X))
    (hK : Qg K) (hKD : j3 e K)
    (hS : S ⊆ interior R) (cW : frontier K = frontier R ∪ S)
    (alI : (Subtype.val : R → U) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → U) ⁻¹' K))
    (s : oG e S) (c : Qa X V3)
    (hc : H \ ((Subtype.val : U → X) '' ((Subtype.val : R → U) ''
      interior ((Subtype.val : R → U) ⁻¹' K))) ⊆ c.source) :
    aPk V3
      (H \ ((Subtype.val : U → X) '' ((Subtype.val : R → U) ''
        interior ((Subtype.val : R → U) ⁻¹' K))))
      ((Subtype.val : U → X) '' S) := by
  classical
  let D := H \ ((Subtype.val : U → X) '' ((Subtype.val : R → U) ''
    interior ((Subtype.val : R → U) ⁻¹' K)))
  let SX := (Subtype.val : U → X) '' S
  let x0 : sphere (0 : V3) 1 := ⟨fun _ => 1, by simp⟩
  let : Nonempty U := ⟨(s.parametrization x0 : U)⟩
  obtain ⟨hD, _, bhB, bJd⟩ :=
    j3.rju hH hHU hK hKD hS cW alI
  have rjv : frontier D = SX := bhB
  let j : Qa U X :=
    U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  have hjs : j.source = univ := rfl
  let T : Set V3 := c '' D
  have hT : Qg T := hD.image_of_continuousOn (c.continuousOn.mono hc)
  have hcD : c.IsImage D T := by
    intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (c.injOn (hc hy) hx heq) ▸ hy
    · intro hxD
      exact mem_image_of_mem c hxD
  have c4Y : frontier T = c '' frontier D := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := hT.isClosed.frontier_subset hz
      exact ⟨x, (hcD.frontier.apply_mem_iff (hc hx)).mp hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hcD.frontier.apply_mem_iff (hc (hD.isClosed.frontier_subset hx))).mpr hx
  let jS : S ≃ₜ SX := j.homeomorphOfImageSubsetSource
    (by rw [hjs]; exact subset_univ _) rfl
  let cS : frontier D ≃ₜ frontier T := c.homeomorphOfImageSubsetSource
    (hD.isClosed.frontier_subset.trans hc) c4Y.symm
  let sT : sphere (0 : V3) 1 ≃ₜ frontier T :=
    ((s.parametrization.trans jS).trans (Homeomorph.setCongr bhB.symm)).trans cS
  have eTP : ∀ z ∈ frontier T,
      ∃ B : Qa V3 V3, z ∈ B.source ∧
        B z 0 = 0 ∧ ∀ w ∈ B.source, w ∈ T ↔ 0 ≤ B w 0 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := c4Y.subset hz
    obtain ⟨y, hy, rfl⟩ := bhB.subset hx
    have hyf : y ∈ frontier K := cW.symm ▸ Or.inr hy
    obtain ⟨ell, v, B0, hv, knE, hzero, _, kF⟩ := hKD.halfspace y hyf
    let B := B0.restrOpen (interior R) isOpen_interior
    have hyB : y ∈ B.source := ⟨knE, hS hy⟩
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro hlin
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [hlin] at hv'
      norm_num at hv'
    have hneg : (-ell).toAffineMap.linear ≠ 0 := by
      intro hlin
      apply hell
      apply LinearMap.ext
      intro u
      have hu := congrArg (fun f : V3 →ₗ[ℝ] ℝ => f u) hlin
      change -(ell.toAffineMap.linear u) = 0 at hu
      exact neg_eq_zero.mp hu
    obtain ⟨a, ha⟩ := abIV (-ell) hneg
    let F := j.trans c
    let B' := (F.symm.trans B).transHomeomorph a.toHomeomorph
    have hyD : (y : X) ∈ D := hD.isClosed.frontier_subset hx
    have hyF : y ∈ F.source :=
      ⟨(show y ∈ j.source by rw [hjs]; exact mem_univ _), hc hyD⟩
    have m4Q : c (y : X) ∈ B'.source := by
      change F y ∈ F.target ∧ F.symm (F y) ∈ B.source
      exact ⟨F.map_source hyF, by rw [F.left_inv hyF]; exact hyB⟩
    refine ⟨B', m4Q, ?_, ?_⟩
    · change a (B (F.symm (F y))) 0 = 0
      rw [F.left_inv hyF, ha]
      change -ell (B0 y) = 0
      rw [hzero, neg_zero]
    · intro w hw
      have hwF : w ∈ F.target := hw.1
      have hwB : F.symm w ∈ B.source := hw.2
      have hwc : w ∈ c.target := hwF.1
      have hwj : c.symm w ∈ j.target := hwF.2
      have aOM : (F.symm w : X) = c.symm w := j.right_inv hwj
      have hBF : B.IsImage K {u | 0 ≤ ell u} := by
        intro u hu
        exact (kF u hu.1).symm
      have hopen : IsOpenMap (ell : V3 → ℝ) :=
        ell.toAffineMap.isOpenMap ell.continuous
          (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
      have hint : interior {u | 0 ≤ ell u} = {u | 0 < ell u} := by
        change interior ((ell : V3 → ℝ) ⁻¹' Ici 0) = (ell : V3 → ℝ) ⁻¹' Ioi 0
        rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici]
      have hBi : B.IsImage (interior K) {u | 0 < ell u} := by
        simpa only [hint] using hBF.interior
      change w ∈ T ↔ 0 ≤ a (B (F.symm w)) 0
      rw [ha]
      change w ∈ T ↔ 0 ≤ -ell (B (F.symm w))
      rw [neg_nonneg]
      calc
        w ∈ T ↔ c.symm w ∈ D := (hcD.symm_apply_mem_iff hwc).symm
        _ ↔ (F.symm w : X) ∈ D := by rw [aOM]
        _ ↔ F.symm w ∉ interior K := bJd _ hwB.2
        _ ↔ ¬ 0 < ell (B (F.symm w)) := not_congr (hBi.apply_mem_iff hwB).symm
        _ ↔ ell (B (F.symm w)) ≤ 0 := not_lt
  have hpair := rjw brown hT sT eTP
  apply hpair.bnm (show SX ⊆ D from by
    rw [← rjv]
    exact hD.isClosed.frontier_subset)
    (c.homeomorphOfImageSubsetSource hc rfl)
  intro x
  change (x : X) ∈ SX ↔ c (x : X) ∈ frontier T
  rw [← rjv]
  exact (hcD.frontier.apply_mem_iff (hc x.property)).symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
def bKt (κ : Type*) :
    (κ → ℝ) ⧸ (afI κ).toAddSubgroup :=
  QuotientAddGroup.mk (fun _ => (256 : ℝ))
structure dJR (κ : Type*) [Fintype κ] where
  map : ((κ → ℝ) ⧸ (afI κ).toAddSubgroup) → (κ → ℝ)
  gXh : Set (κ → ℝ)
  compact : Qg gXh
  mCD : IsLocalHomeomorphOn map {bKt κ}ᶜ
  image_subset : map '' {bKt κ}ᶜ ⊆ gXh
  core : ∀ x : κ → ℝ, ‖x‖ ≤ 3 →
    QuotientAddGroup.mk x ≠ bKt κ ∧ map (QuotientAddGroup.mk x) = x
  abJo : k7
    (map ∘ (QuotientAddGroup.mk : (κ → ℝ) → _))
    (QuotientAddGroup.mk ⁻¹' {bKt κ}ᶜ)
private theorem rjS
    {κ V T : Type*} [Fintype κ] [Qc V] [Qe ℝ V]
    [FiniteDimensional ℝ V] [Qb T]
    (t : ((κ → ℝ) ⧸ (afI κ).toAddSubgroup) ≃ₜ T)
    (a : (κ → ℝ) ≃L[ℝ] V) (q : V → T) (p : T)
    (hquot : ∀ x, t (QuotientAddGroup.mk x) = q (a x))
    (hp : t (bKt κ) = p)
    (f : T → V) (K : Set V) (hK : Qg K)
    (hf : IsLocalHomeomorphOn f {p}ᶜ) (himage : f '' {p}ᶜ ⊆ K)
    (lP : ∀ x : κ → ℝ, ‖x‖ ≤ 3 → q (a x) ≠ p ∧ f (q (a x)) = a x)
    (hPL : k7 (f ∘ q) (q ⁻¹' {p}ᶜ)) :
    Nonempty (dJR κ) := by
  have hpre (x) : t x ∈ ({p}ᶜ : Set T) ↔
      x ∈ ({bKt κ}ᶜ : Set _) := by
    simp only [mem_compl_iff, mem_singleton_iff, ← hp, t.injective.eq_iff]
  have hloc : IsLocalHomeomorphOn (a.symm ∘ f ∘ t)
      {bKt κ}ᶜ :=
    a.symm.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn.comp
      (hf.comp t.isLocalHomeomorph.isLocalHomeomorphOn (fun x hx => (hpre x).mpr hx))
      (fun _ _ => mem_univ _)
  have hdomain : a ⁻¹' (q ⁻¹' {p}ᶜ) =
      (QuotientAddGroup.mk : (κ → ℝ) → _) ⁻¹' {bKt κ}ᶜ := by
    ext x
    change q (a x) ∈ ({p}ᶜ : Set T) ↔ _
    rw [← hquot x]
    exact hpre _
  have abJp := hPL.comp
    (adV a.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ)
  have abJq := (adV
    a.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ).comp abJp
  refine ⟨⟨a.symm ∘ f ∘ t, a.symm '' K, hK.image a.symm.continuous, hloc, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f (t x), himage ⟨t x, (hpre x).mpr hx, rfl⟩, rfl⟩
  · intro x hx
    obtain ⟨hne, heq⟩ := lP x hx
    refine ⟨?_, ?_⟩
    · intro he
      exact hne ((hquot x).symm.trans ((congrArg t he).trans hp))
    · change a.symm (f (t (QuotientAddGroup.mk x))) = x
      rw [hquot, heq, a.symm_apply_apply]
  · have z8 : k7 (fun x => a.symm (f (q (a x))))
        (a ⁻¹' (q ⁻¹' {p}ᶜ)) := by
      simpa only [preimage_univ, inter_univ, univ_inter, Function.comp_def,
        ContinuousAffineEquiv.coe_toContinuousAffineMap,
        ContinuousLinearEquiv.coe_toContinuousAffineEquiv] using abJq
    rw [hdomain] at z8
    apply z8.congr
    intro x _
    change a.symm (f (q (a x))) = a.symm (f (t (QuotientAddGroup.mk x)))
    rw [hquot]
private theorem abJr
    (p : ℝ) [Fact (0 < p)] (e : Qa (Qd p) ℝ)
    (hPL : ∀ a, (AddCircle.openPartialHomeomorphCoe p a).trans e ∈
      jz ℝ) :
    k7 (fun x : ℝ => e (x : Qd p))
      (((↑) : ℝ → Qd p) ⁻¹' e.source) := by
  apply k7.locality
  intro x hx
  let Q := AddCircle.openPartialHomeomorphCoe p (x - p / 2)
  have hxQ : x ∈ Q.source := by
    change x - p / 2 < x ∧ x < x - p / 2 + p
    constructor <;> linarith [Fact.out (p := 0 < p)]
  refine ⟨Q.source, hxQ, ?_⟩
  have h := (amL _).mp (hPL (x - p / 2))
  exact h.mono
    ((e.open_source.preimage (AddCircle.continuous_mk' p)).inter Q.open_source)
    (fun _ hy => ⟨hy.2, hy.1⟩)
private theorem abJs
    (p : ℝ) [Fact (0 < p)] (z : AddCircle p × AddCircle p)
    (f : (AddCircle p × AddCircle p) → ℝ × ℝ)
    (hPL : ∀ a b,
      let Q := (AddCircle.openPartialHomeomorphCoe p a).prod
        (AddCircle.openPartialHomeomorphCoe p b)
      k7 (f ∘ Q) (Q.source ∩ Q ⁻¹' {z}ᶜ)) :
    k7 (fun x : ℝ × ℝ => f ((x.1 : AddCircle p), (x.2 : AddCircle p)))
      ((fun x : ℝ × ℝ => ((x.1 : AddCircle p), (x.2 : AddCircle p))) ⁻¹' {z}ᶜ) := by
  let q : (ℝ × ℝ) → (AddCircle p × AddCircle p) := fun x =>
    ((x.1 : AddCircle p), (x.2 : AddCircle p))
  have hq : Continuous q :=
    ((AddCircle.continuous_mk' p).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' p).comp continuous_snd)
  apply k7.locality
  intro x hx
  let Q := (AddCircle.openPartialHomeomorphCoe p (x.1 - p / 2)).prod
    (AddCircle.openPartialHomeomorphCoe p (x.2 - p / 2))
  have hxQ : x ∈ Q.source := by
    change (x.1 - p / 2 < x.1 ∧ x.1 < x.1 - p / 2 + p) ∧
      (x.2 - p / 2 < x.2 ∧ x.2 < x.2 - p / 2 + p)
    constructor <;> constructor <;> linarith [Fact.out (p := 0 < p)]
  refine ⟨Q.source, hxQ, ?_⟩
  exact (hPL (x.1 - p / 2) (x.2 - p / 2)).mono
    ((isClosed_singleton.isOpen_compl.preimage hq).inter Q.open_source)
    (fun _ hy => ⟨hy.2, hy.1⟩)
private theorem rjT :
    ((256 : ℝ) : Qd (4 * (128 : ℝ))) = ((-256 : ℝ) : Qd (4 * (128 : ℝ))) := by
  convert AddCircle.coe_add_period (4 * (128 : ℝ)) (-256) using 1
  norm_num
theorem abJt :
    Nonempty (dJR (Fin 1)) := by
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let C := Qd (4 * (128 : ℝ))
  let t := (aHc (Fin 1)).trans (Homeomorph.funUnique (Fin 1) C)
  let a := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  obtain ⟨e, K, hs, _, hK, hbound, lP, hPL⟩ :=
    AddCircle.abJu
      (4 * (128 : ℝ)) 3 (by norm_num)
  have hes : e.source = {((256 : ℝ) : C)}ᶜ := by
    rw [hs]
    congr 2
    norm_num
    exact rjT.symm
  apply rjS t a (fun x : ℝ => (x : C)) ((256 : ℝ) : C)
    (fun _ => rfl) rfl e K hK
  · simpa only [hes] using
      IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn e
  · simpa only [hes] using hbound
  · intro x hx
    have hx0 : x 0 ∈ Icc (-3 : ℝ) 3 := by
      have hb := (norm_le_pi_norm x 0).trans hx
      simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using hb
    obtain ⟨hxe, heq⟩ := lP (x 0) hx0
    refine ⟨?_, heq⟩
    rw [hes] at hxe
    exact hxe
  · simpa only [hes, Function.comp_def] using abJr (4 * (128 : ℝ)) e hPL
theorem abJv :
    Nonempty (dJR (Fin 2)) := by
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let C := Qd (4 * (128 : ℝ))
  let t := (aHc (Fin 2)).trans (Homeomorph.finTwoArrow (X := C))
  let a := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let q : (ℝ × ℝ) → C × C := fun x => ((x.1 : C), (x.2 : C))
  let p := AddCircle.b75 (4 * (128 : ℝ)) 0
  obtain ⟨f, K, hf, hK, himage, lP, hPL⟩ :=
    wZ.abJw
      (L := 128) (d := 8) (D := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp : t (bKt (Fin 2)) = p := by
    change (((256 : ℝ) : C), ((256 : ℝ) : C)) = p
    simp [p, AddCircle.gXi]
    norm_num
  apply rjS t a q p (fun _ => rfl) hp f K hK hf himage
  · intro x hx
    have hxi (i : Fin 2) : |x i| ≤ 3 := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans hx
    obtain ⟨e, hs, _, hc, _⟩ :=
      AddCircle.rjU
        (4 * (128 : ℝ)) 3 (by norm_num)
    have hne : ((x 0 : ℝ) : C) ≠ ((256 : ℝ) : C) := by
      have f0H := (hc (x 0) (abs_le.mp (hxi 0))).1
      rw [hs] at f0H
      intro he
      apply f0H
      change ((x 0 : ℝ) : C) = ((-(4 * 128) / 2 : ℝ) : C)
      rw [he, rjT]
      norm_num
    refine ⟨?_, ?_⟩
    · intro he
      apply hne
      have he' := congrArg Prod.fst he
      norm_num [q, a, p, AddCircle.gXi] at he' ⊢
      exact he'
    · exact lP (x 0) ⟨by linarith [(abs_le.mp (hxi 0)).1],
          by linarith [(abs_le.mp (hxi 0)).2]⟩
        (x 1) ⟨by linarith [(abs_le.mp (hxi 1)).1],
          by linarith [(abs_le.mp (hxi 1)).2]⟩
  · exact abJs (4 * (128 : ℝ)) p f hPL
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qc F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem abOQ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    {D : Set F} (hD : Qg D) (brQ : Convex ℝ D)
    (a90 : (interior D).Nonempty) (cMd : Module.finrank ℝ F = 3)
    (e : K.space ≃ₜ frontier D) (he : e.f8)
    {C : Set E} (hC : Qg C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (hKC : K.space ⊆ interior C)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJC : J.space = C)
    (base : ∀ W : aIv E,
      W.bwY → W.cxf →
      (∀ c, W.aDx c = 0) → W.carrier ⊆ interior C →
      (∃ e : W.carrier ≃ₜ frontier (aqr 1), e.f8) →
      bY7 W.carrier C) :
    bY7 K.space C := by
  obtain ⟨W, hWK, hWA, _, hfinite, ajv, dJV, fxV⟩ :=
    K.abEu A hK hA hpure k9
  have bi8 : W.cxf := by
    refine ⟨A '' K.vertices, hfinite, ?_⟩
    simpa only [hWA] using ajv
  have hWC : W.carrier ⊆ interior C := hWK.symm ▸ hKC
  have oq : ∃ f : W.carrier ≃ₜ frontier (aqr 1), f.f8 := by
    rw [hWK]
    exact he.reY hD brQ a90 cMd
  have akj := aIv.kn6
    hdim hC hcv hne J hJ hJC base W dJV fxV bi8 hWC oq
  exact hWK ▸ akj
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def iLc (a : vG)
    (L : cZ ≃L[ℝ] cZ) (b r : ℝ) (w : aZ) : ℝ :=
  r * b * ‖L ((cDN a L).symm w).val‖ / 4
theorem aab6 (a : vG)
    (L : cZ ≃L[ℝ] cZ) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) (w : aZ) :
    0 < iLc a L b r w := by
  exact div_pos (mul_pos (mul_pos hr hb)
    (norm_pos_iff.mpr (cDJ L ((cDN a L).symm w))))
      (by norm_num)
theorem aab7 (a : vG)
    (L : cZ ≃L[ℝ] cZ) (b r : ℝ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (iLc a L b r) := by
  let : Fact (Module.finrank ℝ cZ = 2 + 1) :=
    ⟨by simp [cZ]⟩
  have hL : ContMDiff (𝓡 2) (𝓡 3) ∞
      (fun w : aZ => L ((cDN a L).symm w).val) :=
    L.contDiff.contMDiff.comp
      (contMDiff_coe_sphere.comp (cDN a L).symm.contMDiff)
  have hnorm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun w : aZ => ‖L ((cDN a L).symm w).val‖) := by
    intro w
    exact (contDiffAt_norm ℝ
      (cDJ L ((cDN a L).symm w))).contMDiffAt.comp
        w hL.contMDiffAt
  exact ((contDiff_const.mul contDiff_id).div_const 4).contMDiff.comp hnorm
@[simp] theorem aab8 (a : vG)
    (L : cZ ≃L[ℝ] cZ) (b r : ℝ) (z : aZ) :
    iLc a L b r (cDN a L z) =
      r * b * ‖L z.val‖ / 4 := by
  unfold iLc
  rw [Diffeomorph.symm_apply_apply]
theorem aab9
    (B₀ B₁ : ahm aqG.{u})
    (hdisjoint : Disjoint (B₀.map '' Metric.ball 0 2) (B₁.map '' Metric.ball 0 2)) :
    ∃ C : ae2 (B₀.closedBall ∪ B₁.closedBall)ᶜ,
    ∃ θ₀ θ₁ : Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
    ∃ k η : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < η ∧ η ≤ 1 / 8 ∧
      (∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        C.inverse (B₁.map ((1 + s) • z.val)) = (θ₁ z, k * s)) ∧
      (∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        C.inverse (B₀.map ((1 + s) • z.val)) = (θ₀ z, 1 - k * s)) := by
  obtain ⟨C, a, L₀, L₁, b, r, ε, hb, hr, hε, hε4, jG, j4⟩ :=
    aaca B₀ B₁ hdisjoint
  let A := iLc a L₀ b r
  obtain ⟨G, k, η, hk, hk2, hη, hη8, hG, hangle, mwl, hGup⟩ :=
    aacc A (aab7 a L₀ b r)
      (aab6 a L₀ hb hr)
  refine ⟨mzr G hG C, cDN a L₀,
    a4P L₁, k, min ε η, hk, hk2, lt_min hε hη,
      (min_le_right _ _).trans hη8, ?_, ?_⟩
  · intro z s hs hsη
    have hsε : s < ε := hsη.trans_le (min_le_left _ _)
    have mAT : s < η := hsη.trans_le (min_le_right _ _)
    have mzv : 1 - 1 / (1 + s) = s / (1 + s) := by
      field_simp [show 1 + s ≠ 0 by linarith]
      ring
    rw [qEy, jG z (1 + s) (by linarith) (by linarith),
      mzv]
    exact mwl (a4P L₁ z) s hs mAT
  · intro z s hs hsη
    have hsε : s < ε := hsη.trans_le (min_le_left _ _)
    have mAT : s < η := hsη.trans_le (min_le_right _ _)
    have aB6 : r * b * aFY (1 + s) * ‖L₀ z.val‖ / 4 =
        A (cDN a L₀ z) * aFY (1 + s) := by
      dsimp only [A]
      rw [aab8]
      ring
    rw [qEy, j4 z (1 + s) (by linarith) (by linarith),
      aB6]
    exact hGup (cDN a L₀ z) s hs mAT
end PoincareMT.M38
end
section
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
theorem qJz (f : cZ → A.carrier)
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2))
    (hinj : Set.InjOn f (Metric.ball 0 2)) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Function.invFunOn f (Metric.ball 0 2))
      (f '' Metric.ball 0 2) := by
  rintro y ⟨x, hx, hxy⟩
  let hlocal := hf ⟨x, hx⟩
  let s := hlocal.localInverse
  have hy : y ∈ s.source := hxy ▸ hlocal.localInverse_mem_source
  have hsy : s y = x := by
    rw [← hxy]
    exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ s y :=
    hlocal.contmdiffOn_localInverse.contMDiffAt (s.open_source.mem_nhds hy)
  have hsd : s y ∈ Metric.ball (0 : cZ) 2 := hsy ▸ hx
  have hn : ∀ᶠ z in 𝓝 y, s z ∈ Metric.ball (0 : cZ) 2 :=
    hs.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hsd)
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [s.open_source.mem_nhds hy, hn] with z hz hsz
  have bIw : z ∈ f '' Metric.ball 0 2 := ⟨s z, hsz, hlocal.localInverse_right_inv hz⟩
  apply hinj (Function.invFunOn_mem bIw) hsz
  rw [Function.invFunOn_eq bIw, hlocal.localInverse_right_inv hz]
noncomputable def qIZ
    (f : cZ → A.carrier)
    (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2))
    (hinj : Set.InjOn f (Metric.ball 0 2)) : ahm A where
  map := f
  inverse := Function.invFunOn f (Metric.ball 0 2)
  agA := hf.contMDiffOn
  yF := qJz f hf hinj
  tA := hinj.leftInvOn_invFunOn
  z7 := fun _ hx => Function.invFunOn_eq hx
  open_embedding := dW2 Metric.isOpen_ball
    hf.contMDiffOn (qJz f hf hinj) hinj.leftInvOn_invFunOn
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aabI {m n : ℕ}
    {p : Fin m → l5.{u}}
    {q : Fin n → l5.{u}}
    {A B : l5.{u}}
    (S : aAG p A)
    (T : aAG q B)
    (hA : Nonempty A.carrier) (hB : Nonempty B.carrier) :
    Nonempty (aAG (Fin.append p q) (a5Y A B)) := by
  let R : aAG (Fin.append p q) (a5Y A T.initial) := {
    initial := a5Y S.initial T.initial
    disjoint_union := kaf S.disjoint_union T.disjoint_union
      (kaH S.operations hA)
      (kaH T.operations hB)
    operations := kaI S.operations T.initial }
  obtain ⟨R'⟩ := eZC (B := a5Y T.initial A) R
    (Diffeomorph.sumComm (𝓡 3) A.carrier ∞ T.initial.carrier)
  exact eZC (R'.trans (kaI T.operations A))
    (Diffeomorph.sumComm (𝓡 3) B.carrier ∞ A.carrier)
private theorem aabJ (m : ℕ)
    (B : Fin (m + 1) → l5.{u})
    (hB : ∀ i, Nonempty (B i).carrier)
    (xO : ∀ i, ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qg (Set.univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (Set.univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨
        Nonempty (a4J (D j))) ∧
      Nonempty (aAG D (B i))) :
    ∃ C : l5.{u}, ∃ U : aAF B C,
      Nonempty C.carrier ∧
      ∃ n : ℕ, ∃ D : Fin n → l5.{u},
        (∀ j, Qg (Set.univ : Set (D j).carrier)) ∧
        (∀ j, IsConnected (Set.univ : Set (D j).carrier)) ∧
        (∀ j, Nonempty (aYj (D j)) ∨
          Nonempty (a4J (D j))) ∧
        Nonempty (aAG D C) := by
  classical
  induction m with
  | zero =>
      obtain ⟨n, D, hc, hn, hs, hS⟩ := xO 0
      have acg : (fun _ : Fin 1 => B 0) = B :=
        funext (fun i => congrArg B (Subsingleton.elim 0 i))
      exact ⟨B 0, acg ▸ fsb (B 0), hB 0, n, D, hc, hn, hs, hS⟩
  | succ m ih =>
      obtain ⟨C, U, hC, n, D, hc, hn, hs, ⟨S⟩⟩ :=
        ih (fun i => B i.castSucc) (fun i => hB i.castSucc)
          (fun i => xO i.castSucc)
      obtain ⟨k, E, hcE, hnE, hsE, ⟨T⟩⟩ := xO (Fin.last (m + 1))
      have acg : Fin.append (fun i : Fin (m + 1) => B i.castSucc)
          (fun _ : Fin 1 => B (Fin.last (m + 1))) = B := by
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          rfl
        · intro j
          have hj : j = 0 := Subsingleton.elim _ _
          subst j
          rw [Fin.append_right]
          rfl
      let aabK : aAF
          (Fin.append (fun i : Fin (m + 1) => B i.castSucc)
            (fun _ : Fin 1 => B (Fin.last (m + 1))))
          (a5Y C (B (Fin.last (m + 1)))) :=
        kaf U (fsb (B (Fin.last (m + 1))))
          hC (hB (Fin.last (m + 1)))
      refine ⟨a5Y C (B (Fin.last (m + 1))),
        Eq.mp (congrArg (fun family => aAF family
          (a5Y C (B (Fin.last (m + 1))))) acg) aabK,
        ⟨Sum.inl (Classical.choice hC)⟩, n + k, Fin.append D E, ?_, ?_, ?_,
        aabI S T hC (hB (Fin.last (m + 1)))⟩
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact hc j
        · intro j
          rw [Fin.append_right]
          exact hcE j
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact hn j
        · intro j
          rw [Fin.append_right]
          exact hnE j
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j
          rw [Fin.append_left]
          exact hs j
        · intro j
          rw [Fin.append_right]
          exact hsE j
theorem mAK (A : l5.{u})
    (hA : Qg (Set.univ : Set A.carrier))
    (xO : ∀ x : A.carrier,
      ∃ n : ℕ, ∃ D : Fin n → l5.{u},
        (∀ j, Qg (Set.univ : Set (D j).carrier)) ∧
        (∀ j, IsConnected (Set.univ : Set (D j).carrier)) ∧
        (∀ j, Nonempty (aYj (D j)) ∨
          Nonempty (a4J (D j))) ∧
        Nonempty (aAG D (av7 A x))) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qg (Set.univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (Set.univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨
        Nonempty (a4J (D j))) ∧
      Nonempty (aAG D A) := by
  obtain ⟨m, r, U, _⟩ := mzD A hA
  cases m with
  | zero =>
      exact ⟨0, (fun i => av7 A (r i)),
        (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
        ⟨U.toAssembly⟩⟩
  | succ m =>
      have hnonempty (i : Fin (m + 1)) : Nonempty (av7 A (r i)).carrier :=
        ⟨⟨r i, mem_connectedComponent⟩⟩
      obtain ⟨C, V, _, n, D, hc, hn, hs, ⟨S⟩⟩ :=
        aabJ m (fun i => av7 A (r i))
          hnonempty (fun i => xO (r i))
      exact ⟨n, D, hc, hn, hs,
        eZC S (z71 V U)⟩
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem qJM
    {X : Type*} [Qb X] {C K W : Set X}
    (hC : IsPreconnected C) (hK : IsClosed K) (hne : K.Nonempty)
    (hW : IsOpen W) (hKW : K ⊆ W) (hWC : W ⊆ C)
    (o9 : IsPreconnected (W \ K)) : IsPreconnected (C \ K) := by
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro a b ha hb hcover hdisjoint
  have mBX : W \ K ⊆ a ∪ b := fun _ hx => hcover ⟨hWC hx.1, hx.2⟩
  have mBY : (W \ K) ∩ (a ∩ b) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hab⟩
    have hbad : y ∈ (C \ K) ∩ (a ∩ b) := ⟨⟨hWC hy.1, hy.2⟩, hab⟩
    simp only [hdisjoint, mem_empty_iff_false] at hbad
  have kH (a b : Set X) (ha : IsOpen a) (hb : IsOpen b)
      (hcover : C \ K ⊆ a ∪ b) (hdisjoint : (C \ K) ∩ (a ∩ b) = ∅)
      (hWa : W \ K ⊆ a) : C \ K ⊆ a := by
    have mBZ : C ⊆ (a ∪ W) ∪ (b \ K) := by
      intro y hy
      by_cases hyK : y ∈ K
      · exact Or.inl (Or.inr (hKW hyK))
      · rcases hcover ⟨hy, hyK⟩ with hya | hyb
        · exact Or.inl (Or.inl hya)
        · exact Or.inr ⟨hyb, hyK⟩
    have mB0 : C ∩ ((a ∪ W) ∩ (b \ K)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hyC, hya, hyb, hyK⟩
      have kbk : y ∈ a := hya.elim id (fun hyW => hWa ⟨hyW, hyK⟩)
      have hbad : y ∈ (C \ K) ∩ (a ∩ b) := ⟨⟨hyC, hyK⟩, kbk, hyb⟩
      simp only [hdisjoint, mem_empty_iff_false] at hbad
    rcases isPreconnected_iff_subset_of_disjoint.mp hC (a ∪ W) (b \ K)
        (ha.union hW) (hb.inter hK.isOpen_compl) mBZ mB0 with hall | hall
    · intro y hy
      exact (hall hy.1).elim id (fun hyW => hWa ⟨hyW, hy.2⟩)
    · obtain ⟨y, hy⟩ := hne
      exact ((hall (hWC (hKW hy))).2 hy).elim
  rcases isPreconnected_iff_subset_of_disjoint.mp o9 a b ha hb
      mBX mBY with hlocal | hlocal
  · exact Or.inl (kH a b ha hb hcover hdisjoint hlocal)
  · exact Or.inr (kH b a hb ha (by rwa [union_comm])
      (by rw [inter_comm b a]; exact hdisjoint) hlocal)
theorem qJN
    {A : l5.{u}} (B : ahm A) :
    IsConnected ((B.map '' Metric.ball 0 2) \ B.closedBall) := by
  let f : e8 → A.carrier := B.map ∘ a02
  have hconnected : IsConnected ((univ : Set aZ) ×ˢ Ioo (0 : ℝ) 1) := by
    let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
    exact isConnected_univ.prod (isConnected_Ioo zero_lt_one)
  have hf : Qj f (univ ×ˢ Ioo (0 : ℝ) 1) := by
    apply B.agA.continuousOn.comp mzV.continuous.continuousOn
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right] using (eA5 hz).2
  have himage : f '' (univ ×ˢ Ioo (0 : ℝ) 1) =
      (B.map '' Metric.ball 0 2) \ B.closedBall := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      have hn := eA5 hz
      have hz2 : a02 z ∈ Metric.ball (0 : cZ) 2 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hn.2
      refine ⟨⟨a02 z, hz2, rfl⟩, ?_⟩
      intro hball
      have hle := (gQk B ⟨a02 z, hz2, rfl⟩).mp hball
      rw [B.tA hz2] at hle
      exact hn.1.not_ge hle
    · rintro y ⟨⟨z, hz, rfl⟩, hy⟩
      have hn : 1 < ‖z‖ := by
        apply lt_of_not_ge
        intro hle
        exact hy ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
      have hn2 : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
      exact ⟨bud z, f4R ⟨hn, hn2⟩,
        congrArg B.map (kah z)⟩
  rw [← himage]
  exact hconnected.image f hf
theorem aag3
    {A : l5.{u}} (hA : IsPreconnected (univ : Set A.carrier))
    {ι : Type*} (B : ι → ahm A)
    (hB : ∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall)
    (s : Finset ι) : IsPreconnected (⋃ i ∈ s, (B i).closedBall)ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, compl_empty] using hA
  | @insert i s hi ih =>
      let U : Set A.carrier := (⋃ j ∈ s, (B j).closedBall)ᶜ
      have hU : IsOpen U := (s.finite_toSet.isClosed_biUnion
        (fun j _ => (bGR (B j) 1 (by norm_num)).isClosed)).isOpen_compl
      have hBU : (B i).closedBall ⊆ U := by
        intro y hy hunion
        obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hunion
        exact disjoint_left.mp (hB i j (fun h => hi (h ▸ hj))) hy hyj
      obtain ⟨D, hD, _, hDU⟩ := kab (B i) hU hBU
      have h := qJM ih
        (bGR D 1 (by norm_num)).isClosed
        (iKI D).nonempty
        (c4i D) (cwb D)
        hDU (qJN D).isPreconnected
      have hset : U \ D.closedBall = (⋃ j ∈ insert i s, (B j).closedBall)ᶜ := by
        rw [hD, Finset.set_biUnion_insert, compl_union, inter_comm]
        rfl
      change IsPreconnected (U \ D.closedBall) at h
      rwa [hset] at h
theorem mAy
    {A : l5.{u}} (hA : IsPreconnected (univ : Set A.carrier))
    {ι : Type*} [Finite ι] (B : ι → ahm A)
    (hB : ∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall)
    (p : A.carrier) (hp : ∀ i, p ∉ (B i).closedBall) :
    IsConnected (⋃ i, (B i).closedBall)ᶜ := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨⟨p, ?_⟩, ?_⟩
  · simpa only [mem_compl_iff, mem_iUnion, not_exists] using hp
  · simpa only [Finset.mem_univ, iUnion_true] using
      aag3 hA B hB Finset.univ
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aag8
    {X : Type*} [Qb X] [T2Space X]
    {ι : Type*} [Finite ι] (K : ι → Set X) (hK : ∀ i, Qg (K i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  classical
  have hpair (i j : ι) : ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧ (i ≠ j → Disjoint U V) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => (h hij).elim⟩
    · obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hdisjoint i j hij)
      exact ⟨U, V, hU, hV, hKU, hKV, fun _ => hUV⟩
  choose U V hU hV hKU hKV hUV using hpair
  refine ⟨fun i => (⋂ j, U i j) ∩ (⋂ j, V j i), ?_, ?_, ?_⟩
  · intro i
    exact (isOpen_iInter_of_finite (hU i)).inter
      (isOpen_iInter_of_finite (fun j => hV j i))
  · intro i x hx
    exact ⟨mem_iInter.mpr (fun j => hKU i j hx),
      mem_iInter.mpr (fun j => hKV j i hx)⟩
  · intro i j hij
    exact (hUV i j hij).mono
      (inter_subset_left.trans (iInter_subset _ j))
      (inter_subset_right.trans (iInter_subset _ i))
theorem qJO
    {A : l5.{u}} {ι : Type*} [Finite ι]
    (B : ι → ahm A)
    (hB : ∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall) :
    ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ (∀ i, a i < 1) ∧
      ∀ i j, i ≠ j → Disjoint
        ((B i).map '' Metric.ball 0 (1 + a i))
        ((B j).map '' Metric.ball 0 (1 + a j)) := by
  obtain ⟨U, hU, hBU, hsep⟩ := aag8
    (fun i => (B i).closedBall)
    (fun i => bGR (B i) 1 (by norm_num)) hB
  have oT (i : ι) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      (B i).map '' Metric.ball 0 (1 + a) ⊆ U i := by
    let V : Set cZ := Metric.ball 0 2 ∩ (B i).map ⁻¹' U i
    have hV : IsOpen V := (gPN (B i)).isOpen_inter_preimage (hU i)
    have hBV : Metric.closedBall (0 : cZ) 1 ⊆ V := by
      intro z hz
      exact ⟨Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz,
        hBU i (mem_image_of_mem _ hz)⟩
    obtain ⟨a, ha, ha1, haV⟩ := ka9 (by norm_num : (0 : ℝ) < 1) hV hBV
    exact ⟨a, ha, ha1, by rintro _ ⟨z, hz, rfl⟩; exact (haV hz).2⟩
  choose a ha ha1 haU using oT
  exact ⟨a, ha, ha1, fun i j hij => (hsep i j hij).mono (haU i) (haU j)⟩
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem z89
    {X : Type*} [Qb X] {B C : Set X}
    (hB : IsClosed B) (hC : IsClosed C) (hconnected : IsPreconnected B)
    (fq : (frontier B).Nonempty)
    (hBC : Disjoint B (frontier C)) (hCB : Disjoint C (frontier B)) :
    Disjoint B C := by
  rcases f4M hC hconnected hBC with hinner | o9
  · obtain ⟨x, hx⟩ := fq
    exact (Set.disjoint_left.mp hCB
      (interior_subset (hinner (hB.frontier_subset hx))) hx).elim
  · exact Set.disjoint_left.mpr (fun _ hx hy => o9 hx hy)
theorem z9a
    (B : ahm aqG.{u})
    (e : Qi (𝓡 3) (𝓡 3) aqG.{u}.carrier aqG.{u}.carrier ∞)
    (yI : Disjoint B.closedBall (e '' frontier B.closedBall))
    (aEm : Disjoint B.closedBall (e.symm '' frontier B.closedBall)) :
    Disjoint B.closedBall (e '' B.closedBall) := by
  have hB : IsClosed B.closedBall :=
    (bGR B 1 (by norm_num)).isClosed
  have hC : IsClosed (e '' B.closedBall) := e.toHomeomorph.isClosedMap _ hB
  have hBC : Disjoint B.closedBall (frontier (e '' B.closedBall)) := by
    change Disjoint B.closedBall (frontier (e.toHomeomorph '' B.closedBall))
    rw [← e.toHomeomorph.image_frontier]
    exact yI
  have hCB : Disjoint (e '' B.closedBall) (frontier B.closedBall) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ fq
    exact Set.disjoint_left.mp aEm hx ⟨e x, fq, e.symm_apply_apply x⟩
  exact z89 hB hC
    (iKI B).isPreconnected
    (f4V B).nonempty hBC hCB
end PoincareMT.M38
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
  {D : Type v} [Qb D] (label : dsJ F T hT → D)
  (aFy : ∀ i, i ∉ S →
    label (.inl (ConnectedComponents.mk (P i).cDI)) =
      label (.inr (ConnectedComponents.mk (P i).bDM)))
noncomputable def dfI (i : Fin (F.event T hT).w6) : Bool → dsJ F T hT
  | false => .inl (ConnectedComponents.mk (P i).cDI)
  | true => .inr (ConnectedComponents.mk (P i).bDM)
theorem z93 (a : S × Bool) (x : auW) (hx : 1 < ‖x.val‖) :
    f4Q F T hT P S label aFy (aL9 F T hT P S a x) =
      label (dfI F T hT P a.1.val a.2) := by
  let y := aL9 F T hT P S a x
  have hy : y.val ∈ ((P a.1.val).cLh a.2).target := by
    have hsource : x ∈ (aL9 F T hT P S a).source := by
      rwa [eA8]
    have h := (aL9 F T hT P S a).map_source hsource
    rwa [iKN] at h
  rcases a with ⟨i, positive⟩
  cases positive with
  | false =>
      have hneg : y.val ∈ (P i.val).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) := by
        obtain ⟨⟨z, s⟩, hs, hmap⟩ := hy
        refine ⟨(z, -s), ⟨Set.mem_univ _, by linarith [hs.2.2], by linarith [hs.2.1]⟩, ?_⟩
        exact hmap
      have hr : y.val ∈ bQD F T hT := (P i.val).eZE hneg
      rw [z8o F T hT P S label aFy y hr]
      exact congrArg (fun c => label (.inl c))
        ((P i.val).mzQ ⟨y.val, hr⟩ hneg)
  | true =>
      have hpos : y.val ∈ (P i.val).collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
        obtain ⟨z, hz, hmap⟩ := hy
        exact ⟨z, hz, hmap⟩
      have hd : y.val ∈ azS F T hT :=
        fun h => Set.disjoint_left.mp (P i.val).mAk hpos h
      rw [z8p F T hT P S label aFy y hd]
      exact congrArg (fun c => label (.inr c))
        ((P i.val).mzS ⟨y.val, hd⟩ hpos)
noncomputable def f43 :
    (j : cLl F T hT P S) → blE F T hT P S j → D
  | .inl y, x => f4Q F T hT P S label aFy
      (a9w F T hT P S (.inl y) x)
  | .inr a, _ => label (dfI F T hT P a.1.val a.2)
theorem qGc (j : cLl F T hT P S)
    {x : blE F T hT P S j}
    (hx : x ∈ (a9w F T hT P S j).source) :
    f43 F T hT P S label aFy j x =
      f4Q F T hT P S label aFy (a9w F T hT P S j x) := by
  cases j with
  | inl y => rfl
  | inr a =>
      exact (z93 F T hT P S label aFy a x
        (by change x ∈ (aL9 F T hT P S a).source at hx
            rwa [eA8] at hx)).symm
theorem qGd
    (a b : Sigma (fun j => blE F T hT P S j))
    (hab : (dXa F T hT P S).Rel a b) :
    f43 F T hT P S label aFy a.1 a.2 =
      f43 F T hT P S label aFy b.1 b.2 := by
  rcases a with ⟨j, x⟩
  rcases b with ⟨k, y⟩
  by_cases hjk : j = k
  · subst k
    have hxy : x = y := by
      simpa only [Poincare.Gluing.avO.Rel, dXa,
        dXb, iKU, OpenPartialHomeomorph.refl_apply, id_eq] using hab.2
    exact congrArg (f43 F T hT P S label aFy j) hxy
  · have h := (c4h (a9w F T hT P S) hjk x y).mp hab
    rw [qGc F T hT P S label aFy j h.1,
      qGc F T hT P S label aFy k h.2.1, h.2.2]
noncomputable def iKV : by9 F T hT P S → D :=
  Quotient.lift (fun a => f43 F T hT P S label aFy a.1 a.2)
    (qGd F T hT P S label aFy)
theorem z94 (j : cLl F T hT P S)
    (x : blE F T hT P S j) :
    iKV F T hT P S label aFy (a5Z F T hT P S j x) =
      f43 F T hT P S label aFy j x := rfl
theorem z95 (j : cLl F T hT P S) :
    Qf (f43 F T hT P S label aFy j) := by
  cases j with
  | inl y =>
      exact (f4Q F T hT P S label aFy).continuous.comp
        (f40 F T hT P S y).continuous
  | inr a => exact continuous_const
theorem z96 : Qf (iKV F T hT P S label aFy) :=
  (continuous_sigma (z95 F T hT P S label aFy)).quotient_lift
    (qGd F T hT P S label aFy)
theorem qGe (a : S × Bool) (x : auW) :
    iKV F T hT P S label aFy ((bYv F T hT P S a).map x.val) =
      label (dfI F T hT P a.1.val a.2) := by
  rw [iKR, z94]
  rfl
include aFy in
theorem z97 [TotallyDisconnectedSpace D] (a b : S × Bool)
    (hne : label (dfI F T hT P a.1.val a.2) ≠
      label (dfI F T hT P b.1.val b.2)) :
    ConnectedComponents.mk ((bYv F T hT P S a).map 0) ≠
      ConnectedComponents.mk ((bYv F T hT P S b).map 0) := by
  intro h
  have heq := congrArg (z96 F T hT P S label aFy).connectedComponentsLift h
  change iKV F T hT P S label aFy ((bYv F T hT P S a).map 0) =
    iKV F T hT P S label aFy ((bYv F T hT P S b).map 0) at heq
  let z : auW := ⟨0, by simp [auW]⟩
  exact hne ((qGe F T hT P S label aFy a z).symm.trans
    (heq.trans (qGe F T hT P S label aFy b z)))
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
open Poincare.Topology
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
attribute [local instance] f5e iLm
noncomputable def ciC
    (R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4)) :
    Qi (𝓡 3) (𝓡 3) vG vG ∞ where
  toFun x := ⟨R x.val, by simpa only [Metric.mem_sphere, dist_zero_right,
    LinearIsometryEquiv.norm_map] using x.property⟩
  invFun x := ⟨R.symm x.val, by simpa only [Metric.mem_sphere, dist_zero_right,
    LinearIsometryEquiv.norm_map] using x.property⟩
  left_inv x := Subtype.ext (R.symm_apply_apply x.val)
  right_inv x := Subtype.ext (R.apply_symm_apply x.val)
  contMDiff_toFun :=
    (R.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
  contMDiff_invFun :=
    (R.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere _
theorem qIG
    (R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4))
    (x : vG) :
    ciC R (-x) = -ciC R x :=
  Subtype.ext (map_neg R x.val)
noncomputable def ciA
    (R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4))
    (x : cZ) : aTR.{u}.carrier :=
  cDQ.cover (ciC R (dfN x))
theorem qIK
    (R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4)) :
    Function.Injective (ciA.{u} R) := by
  intro x y h
  rcases (cDQ.fibers _ _).mp h with h | h
  · exact Function.LeftInverse.injective qHS
      ((ciC R).injective h)
  · rw [← qIG] at h
    have hxy := (ciC R).injective h
    have hzero := congrArg (fun z : vG => z.val 0) hxy
    have hx := kaT x
    have hy := kaT y
    change (dfN x).val 0 = -(dfN y).val 0 at hzero
    linarith
theorem aaeF
    (R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ciA.{u} R) := by
  intro x
  exact ((aac6.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
    (mem_univ x)).comp (𝓡 3) vG
    ((ciC R).isLocalDiffeomorph _)).comp
      (𝓡 3) aTR.carrier (cDQ.aHq _)
theorem aaeG
    (R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4)) :
    ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) cZ
        aTR.{u}.carrier ∞,
      e.source = univ ∧ e.target = range (ciA R) ∧
        (e : cZ → aTR.carrier) = ciA R := by
  simpa only [image_univ] using mz1
    (ciA.{u} R) (aaeF R)
    isOpen_univ (qIK R).injOn
theorem qII : dfN 0 = cKI 2 := by
  have hv : coJ 0 = (cKI 2).val := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [coJ, cKI]
  apply Subtype.ext
  change ‖coJ 0‖⁻¹ • coJ 0 = _
  rw [hv, norm_eq_of_mem_sphere, inv_one, one_smul]
theorem aaeH (p : aTR.{u}.carrier) :
    ∃ R : Qh ℝ (Fin 4) ≃ₗᵢ[ℝ] Qh ℝ (Fin 4),
    ∃ B : ahm aTR.{u},
      B.map = ciA R ∧ B.map 0 = p := by
  let a := eZQ p.down
  let R := (ℝ ∙ ((cKI 2).val - a.val))ᗮ.reflection
  have hR : R (cKI 2).val = a.val :=
    Submodule.reflection_sub (by simp)
  obtain ⟨e, hes, _, he⟩ := aaeG.{u} R
  let B : ahm aTR.{u} := {
    map := e
    inverse := e.symm
    agA := e.contMDiffOn_toFun.mono (hes.symm ▸ subset_univ _)
    yF := e.contMDiffOn_invFun.mono (by
      rintro y ⟨x, hx, rfl⟩
      exact e.map_source (hes.symm ▸ mem_univ x))
    tA := fun x _ => e.toPartialEquiv.left_inv (hes.symm ▸ mem_univ x)
    z7 := by
      rintro y ⟨x, hx, rfl⟩
      exact e.toPartialEquiv.right_inv (e.map_source (hes.symm ▸ mem_univ x))
    open_embedding := (e.toOpenPartialHomeomorph.isOpenEmbedding hes).comp
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal }
  refine ⟨R, B, he, ?_⟩
  change e 0 = p
  rw [he]
  change cDQ.cover (ciC R (dfN 0)) = p
  rw [qII]
  have ha : ciC R (cKI 2) = a := Subtype.ext hR
  rw [ha]
  exact congrArg ULift.up (ka4 p.down)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.M38
theorem aaal {ι : Type v} [DecidableEq ι]
    (stage : Finset ι → l5.{u}) (cuts : Finset ι)
    (next : ∀ s ⊆ cuts, s.Nonempty → ∃ i ∈ s,
      ∃ beta : Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
        Nonempty (a66 (stage s) (bwE.{u} beta)
          (stage (s.erase i))))
    {n : ℕ} {pieces : Fin n → l5.{u}}
    (S : aAG pieces (stage cuts)) :
    ∃ m : ℕ, ∃ beta : Fin m → Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
      Nonempty (aAG
        (Fin.append pieces (fun j => bwE.{u} (beta j))) (stage ∅)) := by
  have aux : ∀ s : Finset ι, s ⊆ cuts →
      ∀ {k : ℕ} {p : Fin k → l5.{u}},
      aAG p (stage s) →
      ∃ m : ℕ, ∃ beta : Fin m → Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
        Nonempty (aAG
          (Fin.append p (fun j => bwE.{u} (beta j))) (stage ∅)) := by
    intro s
    refine Finset.strongInductionOn s ?_
    intro t ih ht k p St
    rcases t.eq_empty_or_nonempty with rfl | hnonempty
    · refine ⟨0, Fin.elim0, ?_⟩
      have heq : Fin.append p (fun j : Fin 0 => bwE.{u} (Fin.elim0 j)) = p := by
        rw [Fin.append_right_nil _ _ rfl]
        rfl
      exact heq.symm ▸ Nonempty.intro St
    · obtain ⟨i, hi, beta, ⟨K⟩⟩ := next t ht hnonempty
      let St' := aaan St K
      obtain ⟨m, gamma, ⟨R⟩⟩ := ih (t.erase i) (Finset.erase_ssubset hi)
        ((Finset.erase_subset i t).trans ht) St'
      refine ⟨1 + m, Fin.append (fun _ : Fin 1 => beta) gamma, ?_⟩
      have acg : Fin.append (fun _ : Fin 1 => bwE.{u} beta)
          (fun j => bwE.{u} (gamma j)) =
          (fun j => bwE.{u} (Fin.append (fun _ : Fin 1 => beta) gamma j)) := by
        funext j
        refine Fin.addCases ?_ ?_ j
        · intro i
          simp only [Fin.append_left]
        · intro i
          simp only [Fin.append_right]
      have R' := aaao R
      rw [acg] at R'
      exact ⟨R'⟩
  exact aux cuts le_rfl S
theorem z9g {ι : Type v}
    (stage : Set ι → l5.{u}) (cuts : Set ι) (hfinite : cuts.Finite)
    (next : ∀ s ⊆ cuts, s.Nonempty → ∃ i ∈ s,
      ∃ beta : Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
        Nonempty (a66 (stage s) (bwE.{u} beta)
          (stage (s \ {i}))))
    {n : ℕ} {pieces : Fin n → l5.{u}}
    (S : aAG pieces (stage cuts)) :
    ∃ m : ℕ, ∃ beta : Fin m → Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
      Nonempty (aAG
        (Fin.append pieces (fun j => bwE.{u} (beta j))) (stage ∅)) := by
  classical
  have hnext : ∀ s ⊆ hfinite.toFinset, s.Nonempty → ∃ i ∈ s,
      ∃ beta : Qi (𝓡 2) (𝓡 2) aZ aZ ∞,
        Nonempty (a66 (stage (s : Set ι)) (bwE.{u} beta)
          (stage ((s.erase i : Finset ι) : Set ι))) := by
    intro s hs hnonempty
    have hsub : (s : Set ι) ⊆ cuts := Set.Finite.subset_toFinset.mp hs
    obtain ⟨i, hi, beta, hK⟩ := next (s : Set ι) hsub hnonempty.to_set
    exact ⟨i, hi, beta, by simpa only [Finset.coe_erase] using hK⟩
  have S' : aAG pieces (stage (hfinite.toFinset : Set ι)) := by
    simpa only [Set.Finite.coe_toFinset] using S
  have h := aaal (fun s : Finset ι => stage (s : Set ι))
    hfinite.toFinset hnext S'
  simpa only [Finset.coe_empty] using h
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
noncomputable def dfQ :
    TopologicalSpace.Opens (aN5 F T hT P S).carrier :=
  ⟨(fsm F T hT P S R)ᶜ, by
    rw [← mBC F T hT P S R hSR]
    exact (qJn F T hT P S R hSR).isOpen_range⟩
noncomputable def mBF :
    bM9 F T hT P S R hSR → dfQ F T hT P S R hSR :=
  fun p => ⟨efK F T hT P S R hSR p, by
    change efK F T hT P S R hSR p ∈ (fsm F T hT P S R)ᶜ
    rw [← mBC F T hT P S R hSR]
    exact Set.mem_range_self p⟩
theorem aafV :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (mBF F T hT P S R hSR) := by
  intro p
  exact qJk (aN5 F T hT P S)
    (dfQ F T hT P S R hSR) (mBF F T hT P S R hSR) p
      (aafT F T hT P S R hSR p)
theorem aafW : Function.Bijective (mBF F T hT P S R hSR) := by
  constructor
  · intro x y h
    exact (qJn F T hT P S R hSR).injective
      (congrArg Subtype.val h)
  · intro q
    have hq := q.property
    change q.val ∈ (fsm F T hT P S R)ᶜ at hq
    rw [← mBC F T hT P S R hSR] at hq
    obtain ⟨p, hp⟩ := hq
    exact ⟨p, Subtype.ext hp⟩
noncomputable def kbc :
    Qi (𝓡 3) (𝓡 3) (bM9 F T hT P S R hSR)
      (dfQ F T hT P S R hSR) ∞ :=
  (aafV F T hT P S R hSR).diffeomorphOfBijective
    (aafW F T hT P S R hSR)
theorem aafX (y : aEE F T hT P R) :
    (kbc F T hT P S R hSR
      ⟨aNk F T hT P R y, fsl F T hT P S R hSR y⟩).val =
        aNk F T hT P S (dfJ F T hT P S R hSR y) :=
  qJj F T hT P S R hSR y
theorem iLx (a : R × Bool) (x : auW) (hx : 1 < ‖x.val‖) :
    (bYv F T hT P R a).map x.val ∈ bM9 F T hT P S R hSR := by
  rw [mAl F T hT P R a x hx]
  exact fsl F T hT P S R hSR _
theorem aafY (a : R × Bool) (x : auW) (hx : 1 < ‖x.val‖) :
    (kbc F T hT P S R hSR
      ⟨(bYv F T hT P R a).map x.val,
        iLx F T hT P S R hSR a x hx⟩).val =
      aNk F T hT P S (dfJ F T hT P S R hSR
        (aL9 F T hT P R a x)) := by
  have heq : (⟨(bYv F T hT P R a).map x.val,
      iLx F T hT P S R hSR a x hx⟩ : bM9 F T hT P S R hSR) =
      ⟨aNk F T hT P R (aL9 F T hT P R a x),
        fsl F T hT P S R hSR _⟩ :=
    Subtype.ext (mAl F T hT P R a x hx)
  rw [heq]
  exact aafX F T hT P S R hSR _
end PoincareMT.M38
end
