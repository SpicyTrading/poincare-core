/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.ConstMulAction
import PoincareCore.Part208
import PoincareCore.Part207
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => AddCircle
local notation:max "Qg" => Continuous
local notation:max "Qh" => ContinuousOn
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
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem zRp
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) {a b δ w : Real}
    (hδ : 0 < δ) (hw : 0 < w) (hsep : a + w < b - w)
    (T : Qa (S1 × Real) S2)
    (hsource : T.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source)
    (hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target)
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) → inner Real v (f (T (q, t))) = t)
    (hleft : ∀ t ∈ Icc a (a + w),
      range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (f (T (q, t)))) =
        range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (f (T (q, a)))))
    (hright : ∀ t ∈ Icc (b - w) b,
      range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (f (T (q, t)))) =
        range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (f (T (q, b)))))
    (A B : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hA : A '' sphere (0 : Hemisphere.Plane v) 1 =
      range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (f (T (q, a)))))
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 =
      range (fun q => (Hemisphere.Plane v).orthogonalProjectionOnto (f (T (q, b)))))
    (u z : Real) (hu : 0 < u) (hz : 0 < z) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 =
        (agE hv a (-u) (neg_ne_zero.mpr hu.ne') A ''
          ah3 v) ∪
        (f '' (T '' (univ ×ˢ Icc a b))) ∪
        (agE hv b z hz.ne' B '' ah3 v) := by
  obtain ⟨Q, hQ, D, _, iJn, dfm, _, j8k⟩ :=
    mvf hf hv hδ hw hsep T
      hsource hT hTi ju hleft hright
  have hab : a < b := by linarith
  have fq : A '' sphere (0 : Hemisphere.Plane v) 1 =
      (B.trans Q) '' sphere (0 : Hemisphere.Plane v) 1 := by
    change A '' sphere (0 : Hemisphere.Plane v) 1 =
      (Q ∘ B) '' sphere (0 : Hemisphere.Plane v) 1
    rw [image_comp, hB, hQ, hA]
  obtain ⟨G, hG⟩ := zRq
    hv a b hab u z hu hz A (B.trans Q) fq
  let L := agE hv a (-u) (neg_ne_zero.mpr hu.ne') A ''
    ah3 v
  let N := f '' (T '' (univ ×ˢ Icc a b))
  let U := agE hv b z hz.ne' B '' ah3 v
  have hDL : D '' L = L := qyz
    hv (show a ≤ a + w / 4 by linarith) hu A D iJn
  have hDU : D '' U = agE hv b z hz.ne' (B.trans Q) ''
      ah3 v := mv6
    hv (show b - w / 4 ≤ b by linarith) hz B Q D dfm
  have hDN : D '' N =
      (fun p : Real × Hemisphere.Plane v => p.1 • v + (A p.2 : E3)) ''
        (Icc a b ×ˢ sphere (0 : Hemisphere.Plane v) 1) := by
    rw [j8k, ← hA]
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, y', hy', rfl⟩, rfl⟩
      exact ⟨(t, y'), ⟨ht, hy'⟩, rfl⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact ⟨(t, A y), ⟨ht, y, hy, rfl⟩, rfl⟩
  refine ⟨G.trans D.symm, ?_⟩
  apply D.injective.image_injective
  change D '' ((D.symm ∘ G) '' sphere (0 : E3) 1) = D '' (L ∪ N ∪ U)
  rw [image_comp, image_image]
  simp only [D.apply_symm_apply, image_id']
  rw [image_union, image_union, hDL, hDN, hDU]
  exact hG
end Poincare.Manifold.kG
end
end
section
open Set Geometry
namespace PoincareMT.aY
attribute [local instance] Classical.propDecidable
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
theorem abwR
    {X E : Type*} [Qb X] [Qb E]
    {C : Set X} {A : Set E} (H : C ≃ₜ A) (F : X → E) (g : E → C)
    (hF : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : A, (g z : X) = (H.symm z : X)) :
    InjOn (fun z ↦ (g z : X)) A ∧
      (∀ x ∈ C, (g (F x) : X) = x) ∧ ∀ z ∈ A, F (g z) = z := by
  have hright (z) (hz : z ∈ A) : F (g z) = z := by
    rw [hg ⟨z, hz⟩]
    exact (hF (H.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  refine ⟨?_, ?_, hright⟩
  · intro z hz w hw hzw
    exact (hright z hz).symm.trans ((congrArg F hzw).trans (hright w hw))
  · intro x hx
    have heq : F x = (H ⟨x, hx⟩ : E) := (hF ⟨x, hx⟩).symm
    rw [heq, hg, H.symm_apply_apply]
theorem qTa
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {D W : Set X}
    (hD : Qe D) (heD : j3 e D)
    (hW : Qe W) (heW : j3 e W) (hne : (D ∪ W).Nonempty)
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ B : Qa X V3,
        x ∈ B.source ∧ B x = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (∀ y ∈ B.source, y ∈ frontier D ↔ B y 0 = 0) ∧
        ∀ y ∈ B.source, y ∈ frontier W ↔ B y 1 = 0) :
    ∃ (s : Finset (D ∪ W : Set X)) (F : X → (s → ℝ × V3)) (C : Set X)
      (T : SimplicialComplex.azB (s → ℝ × V3))
      (H : C ≃ₜ T.ambient.space) (g : (s → ℝ × V3) → C)
      (f : (s → ℝ × V3) × ℝ → (s → ℝ × V3)),
      Qe C ∧ D ∪ W ⊆ interior C ∧ Qg F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      T.ambient.space = F '' C ∧
      (T.marked 0).space = F '' W ∧
      (T.marked 1).space = F '' frontier W ∧
      (T.marked 2).space = F '' (frontier D ∩ W) ∧
      (T.marked 3).space = F '' (frontier D ∩ frontier W) ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Qh g T.ambient.space ∧
      (∀ z : T.ambient.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z ↦ (g z : X)) T.ambient.space ∧
      InjOn (fun z ↦ (g z : X)) T.ambient.space ∧
      (∀ x ∈ C, (g (F x) : X) = x) ∧
      (∀ z ∈ T.ambient.space, F (g z) = z) ∧
      fF f ((T.marked 2).space ×ˢ I) ∧
      InjOn f ((T.marked 2).space ×ˢ I) ∧
      MapsTo f ((T.marked 2).space ×ˢ I) T.ambient.space ∧
      f '' ((T.marked 2).space ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.ad3 {(p : s → ℝ × V3)} ∧
      (∀ x ∈ (T.marked 2).space, f (x, 0) = x) ∧
      (∀ z ∈ (T.marked 2).space ×ˢ I, (g (f z) : X) ∈ W) ∧
      (∀ z ∈ (T.marked 2).space ×ˢ I, (g (f z) : X) ∈ D ↔ 0 ≤ z.2) ∧
      (∀ z ∈ (T.marked 2).space ×ˢ I, (g (f z) : X) ∈ frontier D ↔ z.2 = 0) ∧
      ∀ z ∈ (T.marked 2).space ×ˢ I,
        (g (f z) : X) ∈ frontier W ↔ (g z.1 : X) ∈ frontier W := by
  classical
  obtain ⟨s, F, C, T, H, g, B, hC, hDC, hFc, hF, hKs,
    hM0, hM1, hM2, hM3, hHF, hgc, hg, abw, _, abp⟩ :=
    abwr hD heD hW heW hne mD
  obtain ⟨f, hf, hfi, himage, hf0, kZ, hpos, hneg⟩ := T.iWT
  obtain ⟨hgi, hleft, hright⟩ := abwR H F g hHF hg
  have hWC : W ⊆ C := fun _ hx ↦ interior_subset (hDC (Or.inr hx))
  have kmj : frontier W ⊆ C := heW.closed.frontier_subset.trans hWC
  have hmem (S : Set X) (hSC : S ⊆ C) (z) (hz : z ∈ T.ambient.space) :
      z ∈ F '' S ↔ (g z : X) ∈ S := by
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyz : (g z : X) = y := heq ▸ hleft y (hSC hy)
      exact hyz.symm ▸ hy
    · intro hzS
      exact ⟨g z, hzS, hright z hz⟩
  have htarget (z) (hz : z ∈ (T.marked 2).space ×ˢ I) :
      ∃ p : (T.marked 2).vertices, f z ∈ T.ad3 {(p : s → ℝ × V3)} :=
    mem_iUnion.mp (himage.subset ⟨z, hz, rfl⟩)
  have hfA : MapsTo f ((T.marked 2).space ×ˢ I) T.ambient.space := by
    intro z hz
    obtain ⟨p, hp⟩ := htarget z hz
    exact T.mJH p (T.cEk p (Finset.mem_singleton_self _) hp)
  refine ⟨s, F, C, T, H, g, f, hC, hDC, hFc, hF, hKs, hM0, hM1, hM2, hM3,
    hHF, hgc, hg, abw, hgi, hleft, hright, hf, hfi, hfA, himage, hf0, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp⟩ := htarget z hz
    exact (hmem W hWC (f z) (hfA hz)).mp (hM0.subset hp.2)
  · intro z hz
    obtain ⟨p, hp⟩ := htarget z hz
    have ab8 := T.cEk p (Finset.mem_singleton_self _) hp
    exact ((abp p).2.2.2.1 _ ab8).trans (hpos p z hz ab8)
  · intro z hz
    obtain ⟨p, hp⟩ := htarget z hz
    have ab8 := T.cEk p (Finset.mem_singleton_self _) hp
    apply ((abp p).2.2.2.2 _ ab8).trans
    constructor
    · intro hh
      exact le_antisymm ((hneg p z hz ab8).mp hh.le) ((hpos p z hz ab8).mp hh.ge)
    · intro ht
      exact le_antisymm ((hneg p z hz ab8).mpr ht.le) ((hpos p z hz ab8).mpr ht.ge)
  · intro z hz
    have hzA := SimplicialComplex.zV (T.arG 2) hz.1
    have reS := hmem (frontier W) kmj (f z) (hfA hz)
    have gWA := hmem (frontier W) kmj z.1 hzA
    rw [← hM1] at reS gWA
    exact reS.symm.trans ((kZ z hz).trans gWA)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
private theorem aa99
    {V E X ι : Type*} [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb X]
    {e : ι → Qa X V3} {N : Set X} {j : V → X}
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (lV : ∀ i k, (e i).symm.trans (e k) ∈ jz V3)
    (hj : e5 e j K.space) (hjB : MapsTo j K.space (frontier N))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier N) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) ↦ c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x) :
    ∃ q : V → E, fF q K.space ∧
      ∀ x : K.space, q x = (HB.symm ⟨j x, hjB x.property⟩ : E) := by
  classical
  let q : V → E := fun x ↦ if hx : x ∈ K.space then HB.symm ⟨j x, hjB hx⟩ else 0
  have abR (x : K.space) : q x = (HB.symm ⟨j x, hjB x.property⟩ : E) := by
    simp only [q, dif_pos x.property]
  have aVd : Qh q K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp
      (hj.continuousOn.domRestrict.subtype_mk (fun x ↦ hjB x.property)))
    convert h using 1
    funext x
    exact abR x
  have aMB : MapsTo q K.space L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (HB.symm ⟨j x, hjB hx⟩).property
  have e2E : e5 e (fun z ↦ c (z, 0)) L.space :=
    e5.ehO L hL hc (by norm_num)
  have f9a : InjOn (fun z ↦ c (z, 0)) L.space := by
    intro x hx y hy hxy
    have aqI := congrArg Subtype.val (hi.injective
      (a₁ := ⟨(x, 0), ⟨hx, by norm_num⟩⟩)
      (a₂ := ⟨(y, 0), ⟨hy, by norm_num⟩⟩) hxy)
    exact congrArg Prod.fst aqI
  have cpG : e5 e ((fun z ↦ c (z, 0)) ∘ q) K.space :=
    hj.congr (by
      intro x hx
      change j x = c (q x, 0)
      rw [abR ⟨x, hx⟩, hbase, HB.apply_symm_apply])
  exact ⟨q, e2E.a4T lV f9a K hK
    aVd aMB cpG, abR⟩
theorem abaa
    {V X ι : Type*} [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {N : Set X} {j : V → X}
    (K A : SimplicialComplex ℝ V) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hAK : A.space ⊆ K.space) (hne : K.space.Nonempty)
    (hN : Qe N) (he : j3 e N)
    (hj : e5 e j K.space)
    (bQV : Topology.IsEmbedding (fun x : K.space ↦ j x))
    (hjB : MapsTo j K.space (frontier N)) :
    ∃ k : V → X, e5 e k K.space ∧
      Topology.IsEmbedding (fun x : K.space ↦ k x) ∧ MapsTo k K.space N ∧
      EqOn k j A.space ∧ ∀ x : K.space, k x ∈ frontier N ↔ (x : V) ∈ A.space := by
  obtain ⟨v, hv⟩ := hne
  have bg0 : N.Nonempty := ⟨j v, he.closed.frontier_subset (hjB hv)⟩
  have bYT : (interior N).Nonempty := closure_nonempty_iff.mp
    (he.aJn.symm ▸ bg0)
  obtain ⟨B, _, hBN, ⟨b⟩⟩ := he.iRl bYT
  obtain ⟨s, L, HB, c, hL, hc, hi, lU, hbase, kZ, _⟩ :=
    gQ6 hN he (hBN.trans interior_subset) b
      isOpen_univ (fun _ _ ↦ mem_univ _)
  obtain ⟨q, hq, abR⟩ := aa99 K hK
    he.compatible hj hjB L hL HB c hc hi hbase
  obtain ⟨h, hh, ju⟩ := K.iPE A hK hA hAK
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have aMB : MapsTo q K.space L.space := by
    intro x hx
    rw [abR ⟨x, hx⟩]
    exact (HB.symm ⟨j x, hjB hx⟩).property
  have aMW (x : K.space) : c (q x, 0) = j x := by
    rw [abR x, hbase, HB.apply_symm_apply]
  let a := fun x : V ↦ (q x, h x)
  have aFg : MapsTo a K.space (L.space ×ˢ I) := by
    intro x hx
    exact ⟨aMB hx, (ju x hx).1.1,
      (ju x hx).1.2.trans (by norm_num)⟩
  have a3w : fF a K.space := hq.prod_mk hh
  let k := c ∘ a
  have bhZ : e5 e k K.space :=
    hc.afH K hK a3w aFg
  have bB0 : InjOn k K.space := by
    intro x hx y hy hxy
    have hpair : (⟨a x, aFg hx⟩ : (L.space ×ˢ I : Set _)) =
        ⟨a y, aFg hy⟩ := hi.injective hxy
    have hqeq : q x = q y := congrArg (fun z : (L.space ×ˢ I : Set _) ↦ z.val.1) hpair
    have f89 : j x = j y := by
      rw [← aMW ⟨x, hx⟩, ← aMW ⟨y, hy⟩, hqeq]
    have hsub : (⟨x, hx⟩ : K.space) = ⟨y, hy⟩ := bQV.injective f89
    exact congrArg Subtype.val hsub
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  have cLy : Topology.IsEmbedding (fun x : K.space ↦ k x) :=
    (bhZ.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy ↦ Subtype.ext (bB0 x.property y.property hxy))).isEmbedding
  refine ⟨k, bhZ, cLy, fun x hx ↦ lU (aFg hx), ?_, ?_⟩
  · intro x hx
    have hzero := (ju x (hAK hx)).2.mpr hx
    change c (q x, h x) = j x
    rw [hzero]
    exact aMW ⟨x, hAK hx⟩
  · intro x
    exact (kZ ⟨a x, aFg x.property⟩).trans (ju x x.property).2
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
structure dZd (t : Stage e S f r C) (K : SimplicialComplex ℝ V)
    (N : K.faces → Set t.Carrier) (R : Set M) (boundary : Set V) where
  map : V → t.Carrier
  bnz : e5 t.charts map K.space
  embedding : IsEmbedding (fun x : K.space ↦ map x)
  region : MapsTo map K.space (t.projection ⁻¹' R)
  proper : ∀ x ∈ K.space, map x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary
  retained : ∀ a : K.faces, MapsTo map (convexHull ℝ (a.val : Set V)) (N a)
structure c5y {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (j : V → t.Carrier)
    (Q : Qa t.Carrier E) (B : Qa s.Carrier E)
    (J : SimplicialComplex ℝ E) (N : K.faces → Set t.Carrier) (R : Set M) where
  source : SimplicialComplex ℝ E
  eDv : SimplicialComplex ℝ E
  targets : K₀.faces → SimplicialComplex ℝ E
  a9B : source.faces.Finite
  f9N : eDv.faces.Finite
  ayU : source.space = Q '' (j '' K₁.space ∩ Q.source) ∩ J.space
  ci5 : eDv.space = Q '' (j '' K₀.space ∩ Q.source) ∩ J.space
  cMA : ∀ a, (targets a).faces.Finite
  e3b : ∀ a : K₀.faces, (targets a).space =
    B '' (((step.projection ∘ step.inclusion) ∘ j) ''
      convexHull ℝ (a.val : Set V) ∩ B.source) ∩ J.space
  eDw : ∀ a b, b ∈ (targets a).faces → b.card ≤ a.val.card
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  subdivision : SimplicialComplex ℝ E
  aJV : SimplicialComplex ℝ E
  aH3 : SimplicialComplex ℝ E
  duy : subdivision.faces.Finite
  fvV : subdivision.aqi J
  cw6 : aJV ≤ subdivision
  dux : aJV.space = source.space
  cw5 : aH3 ≤ aJV
  bU8 : aH3.space = eDv.space
  eDy : ∀ a ∈ aJV.faces,
    (∀ v ∈ a, v ∈ aH3.vertices) → a ∈ aH3.faces
  coordinates : aCl J.space eDv.space epsilon
  bQ6 : subdivision.n9 (coordinates.map 1)
  fvW : SimplicialComplex ℝ E
  kj7 : fvW.faces.Finite
  kj8 : fvW.space = coordinates.map 1 '' source.space
  position : ∀ a b, b ∈ aJV.faces → b ∉ aH3.faces →
    ∀ c, c ∈ (targets a).faces →
      affineSpan ℝ (coordinates.map 1 '' (b : Set E) ∪ (c : Set E)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (coordinates.map 1 '' (b : Set E))))
          (convexHull ℝ (c : Set E))
  ambient : I → t.Carrier ≃ₜ t.Carrier
  continuous : Qg (fun z : I × t.Carrier ↦ ambient z.1 z.2)
  bp3 : Qg (fun z : I × t.Carrier ↦ (ambient z.1).symm z.2)
  zero : ∀ x, ambient 0 x = x
  dgU : ∀ u, EqOn (ambient u) (Q.symm ∘ coordinates.map u ∘ Q) Q.source
  outside : ∀ u, EqOn (ambient u) id (Q.symm '' J.space)ᶜ
  gVa : ∀ u, EqOn (ambient u) id (j '' K₀.space)
  frontier : ∀ u, EqOn (ambient u) id (frontier (t.projection ⁻¹' R))
  region : ∀ u, (ambient u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R
  bnz : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz E
  bbs : ∀ u k l, (t.charts k).symm.trans
    ((ambient u).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz E
  retained : ∀ u a, MapsTo (ambient u ∘ j) (convexHull ℝ (a.val : Set V)) (N a)
theorem Step.abe6 {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {N : K.faces → Set t.Carrier} {R : Set M} {boundary : Set V}
    (state : dZd t K N R boundary)
    (face : Finset V) (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (Q : Qa t.Carrier E) (B : Qa s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz E)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    (hfree : ∀ x ∈ convexHull ℝ (face : Set V),
      x ∉ K₀.space → Q (state.map x) ∈ interior J.space)
    (lU : Q.source ⊆ interior (t.projection ⁻¹' R))
    (hN : ∀ a, IsOpen (N a)) :
    Nonempty (c5y step K K₀ K₁ state.map Q B J N R) := by
  obtain ⟨P, P₀, L, ε, hP, hP₀, hε, hPs, a55, hL,
    K', T, T₀, H, hK', mV5, hT, hTs, hT₀, cK7, kL, a18,
    ⟨J', hJ', hJ's⟩, bUM, G, hG, apS, hzero, oA, hout, hprefix, _,
    cW, wD, anu, eib, aas⟩ :=
    step.abeZ K K₀ K₁ hK hK₀ hK₁ state.bnz
      face hsource Q B hQ hB J hJ hcv hJQ hJB hfree R (frontier R) Subset.rfl
      lU ∅ (by simp) N hN state.retained
  exact ⟨{
    source := P
    eDv := P₀
    targets := L
    a9B := hP
    f9N := hP₀
    ayU := hPs
    ci5 := a55
    cMA := fun a ↦ (hL a).1
    e3b := fun a ↦ (hL a).2.1
    eDw := fun a ↦ (hL a).2.2
    epsilon := ε
    epsilon_pos := hε
    subdivision := K'
    aJV := T
    aH3 := T₀
    duy := hK'
    fvV := mV5
    cw6 := hT
    dux := hTs
    cw5 := hT₀
    bU8 := cK7
    eDy := kL
    coordinates := H
    bQ6 := a18
    fvW := J'
    kj7 := hJ'
    kj8 := hJ's
    position := bUM
    ambient := G
    continuous := hG
    bp3 := apS
    zero := hzero
    dgU := oA
    outside := hout
    gVa := hprefix
    frontier := cW
    region := fun u ↦ (wD u).1
    bnz := anu
    bbs := eib
    retained := aas }⟩
def dZd.move {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {N : K.faces → Set t.Carrier} {R : Set M} {boundary : Set V}
    (state : dZd t K N R boundary)
    {Q : Qa t.Carrier E} {B : Qa s.Carrier E}
    {J : SimplicialComplex ℝ E}
    (motion : c5y step K K₀ K₁ state.map Q B J N R) :
    dZd t K N R boundary where
  map := motion.ambient 1 ∘ state.map
  bnz := state.bnz.cwp K hK (motion.ambient 1)
    t.cover (motion.bnz 1)
  embedding := (motion.ambient 1).isEmbedding.comp state.embedding
  region := by
    intro x hx
    change state.map x ∈ (motion.ambient 1) ⁻¹' (t.projection ⁻¹' R)
    rw [motion.region]
    exact state.region hx
  proper := by
    intro x hx
    have cW : (motion.ambient 1) ⁻¹' frontier (t.projection ⁻¹' R) =
        frontier (t.projection ⁻¹' R) := by
      rw [(motion.ambient 1).preimage_frontier, motion.region]
    exact (Set.ext_iff.mp cW (state.map x)).trans (state.proper x hx)
  retained := motion.retained 1
end Geometry.aaU
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => Set.prod Q I
variable {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
theorem abeO {A S B : Set E}
    (a : Cyl ≃ₜ A) (c : Cyl ≃ₜ S) (b : Cyl ≃ₜ B)
    (ha : a.f8) (hc : c.f8) (hb : b.f8)
    (hdis : Disjoint A B) (σ τ : ℝ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hac : ∀ x : Cyl, (a x : E) ∈ S ↔ x.val.2 = σ)
    (hca : ∀ x : Cyl, (c x : E) ∈ A ↔ x.val.2 = -1)
    (hcb : ∀ x : Cyl, (c x : E) ∈ B ↔ x.val.2 = 1)
    (hbc : ∀ x : Cyl, (b x : E) ∈ S ↔ x.val.2 = τ) :
    ∃ (T : Set E) (H : Cyl ≃ₜ T) (q : Q ≃ₜ Q),
      H.f8 ∧ q.f8 ∧ S ⊆ T ∧ T ⊆ (A ∪ S) ∪ B ∧
      (∀ u : Q, (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩ : E) =
        a ⟨(u, 0), u.property, by norm_num, by norm_num⟩) ∧
      ∀ u : Q, (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩ : E) =
        b ⟨(q u, 0), (q u).property, by norm_num, by norm_num⟩ := by
  obtain ⟨Z, A0, hA0, hZA, hA0S, hSZ, abeS, _⟩ :=
    q7g a ha σ hσ hac
  obtain ⟨W, B0, hB0, hWB, c5j, hSW, abeT, _⟩ :=
    q7g b hb τ hτ hbc
  obtain ⟨J, hJ, hJv⟩ := abeI
  let B1 := J.trans B0
  have hB1 : B1.f8 := hJ.trans hB0
  have c5k (x : Cyl) : (B1 x : E) ∈ S ↔ x.val.2 = -1 := by
    change (B0 (J x) : E) ∈ S ↔ _
    rw [c5j, hJv]
    change -x.val.2 = 1 ↔ x.val.2 = -1
    constructor <;> intro h <;> linarith
  have hcZ (x : Cyl) : (c x : E) ∈ Z ↔ x.val.2 = -1 :=
    (hSZ (c x) (c x).property).trans (hca x)
  have hcW (x : Cyl) : (c x : E) ∈ W ↔ x.val.2 = 1 :=
    (hSW (c x) (c x).property).trans (hcb x)
  have hZW : Disjoint Z W := hdis.mono hZA hWB
  obtain ⟨H, q, hH, hq, hHA, hHB⟩ :=
    abeM A0 c B1 hA0 hc hB1 hZW hA0S hcZ hcW c5k
  refine ⟨(Z ∪ S) ∪ W, H, q, hH, hq, fun _ hx ↦ Or.inl (Or.inr hx), ?_,
    fun u ↦ (hHA u).trans (abeS u), ?_⟩
  · intro x hx
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (hZA h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hWB h)
  · intro u
    have hrev : J ⟨(q u, 1), (q u).property, by norm_num, le_rfl⟩ =
        ⟨(q u, -1), (q u).property, le_rfl, by norm_num⟩ := by
      apply Subtype.ext
      exact (hJv _).trans (by rfl)
    refine (hHB u).trans ?_
    change (B0 (J _) : E) = _
    rw [hrev]
    exact abeT (q u)
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry wZ
open PoincareMT.aY.dO PoincareMT.aY.dO.aef
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem abh4
    {X : Type*} {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).vH) (amM : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).vH) (b71 : ∀ i, Function.Injective (I i))
    (bh7 : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (fwf : Disjoint (closure (P false).inside) (closure (P true).inside))
    (H : closure (I false).inside ≃ₜ closure (I true).inside) (hH : H.f8)
    {L d : ℝ}
    (c : (i : Bool) → m9 L d ≃ₜ ↥(closure (P i).inside \ (I i).inside))
    (f g : V2 → X) (a : Bool → P2 → X)
    (ha : ∀ i, Function.Injective (fun p : m9 L d => a i p))
    (cpw : Disjoint (a false '' m9 L d) (a true '' m9 L d))
    (aYq : ∀ x : closure (I false).inside, g (H x) = f x)
    (aWN : ∀ x : closure (I true).inside, g (H.symm x) = f x)
    (hout : EqOn g f (D \ ((P false).inside ∪ (P true).inside)))
    (ad6 : ∀ i (p : m9 L d), g (c i p) = a i p)
    (mD : ∀ x ∈ (closure (P false).inside \ (I false).inside) ∪
        (closure (P true).inside \ (I true).inside),
      ∀ y ∈ (closure (I false).inside ∪ closure (I true).inside) ∪
        (D \ ((P false).inside ∪ (P true).inside)), g x = g y ↔ x = y) :
    let K := (closure (I false).inside ∪ closure (I true).inside) ∪
      (D \ ((P false).inside ∪ (P true).inside))
    ∃ j : K → V2, bnA f g K j ∧ range j = K ∧
      (∀ x : closure (I false).inside, j ⟨x, Or.inl (Or.inl x.property)⟩ = (H x : V2)) ∧
      (∀ x : closure (I true).inside, j ⟨x, Or.inl (Or.inr x.property)⟩ = (H.symm x : V2)) ∧
      (∀ x : ↥(D \ ((P false).inside ∪ (P true).inside)),
        j ⟨x, Or.inr x.property⟩ = x) ∧
      (∃ J : V2 → V2, fF J K ∧ ∀ x : K, J x = j x) := by
  classical
  dsimp only
  let S := fun i => closure (I i).inside
  let C := fun i => closure (P i).inside \ (I i).inside
  let O := D \ ((P false).inside ∪ (P true).inside)
  let K := (S false ∪ S true) ∪ O
  obtain ⟨hcover, _, _, bY3, b3y, _, _, _, cMw, bER, _, _⟩ :=
    kkt P I hP amM hI b71 bh7 hIP fwf
  let j0 : S false → V2 := fun x => H x
  let j1 : S true → V2 := fun x => H.symm x
  let jA := bBt bY3 j0 j1
  let jB : O → V2 := Subtype.val
  let j := bBt b3y jA jB
  have hr0 : range j0 = S true := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (H y).property,
      fun hx => ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩⟩
  have hr1 : range j1 = S false := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (H.symm y).property,
      fun hx => ⟨H ⟨x, hx⟩, congrArg Subtype.val (H.symm_apply_apply _)⟩⟩
  have hrA : range jA = S false ∪ S true := by
    rw [c5d, hr0, hr1, union_comm]
  have hrB : range jB = O := Subtype.range_val
  have hr : range j = K := by rw [c5d, hrA, hrB]
  have hAi : Function.Injective jA := dYP bY3
    (Subtype.val_injective.comp H.injective) (Subtype.val_injective.comp H.symm.injective)
    (by rw [hr0, hr1]; exact bY3.symm)
  have hji : Function.Injective j := dYP b3y hAi
    Subtype.val_injective (by rwa [hrA, hrB])
  have hAc : Continuous jA := eCZ bY3 isClosed_closure
    isClosed_closure (continuous_subtype_val.comp H.continuous)
    (continuous_subtype_val.comp H.symm.continuous)
  have hjc : Continuous j := eCZ b3y
    (isClosed_closure.union isClosed_closure) cMw hAc continuous_subtype_val
  have cVZ (x : (S false ∪ S true : Set V2)) : g (jA x) = f x :=
    dYQ bY3 aYq aWN x
  have aas (x : K) : g (j x) = f x :=
    dYQ b3y cVZ (fun y => hout y.property) x
  have hcov : range j ∪ (C false ∪ C true) = D := by rw [hr]; exact hcover
  have azf (i : Bool) (x : C i) : (c i ((c i).symm x) : V2) = x :=
    congrArg Subtype.val ((c i).apply_symm_apply x)
  have af9 : ∀ z ∈ C false ∪ C true, ∀ w ∈ D, g w = g z → w = z := by
    intro z hz w hw heq
    rcases hcov.symm.subset hw with hwj | hwc
    · exact ((mD z hz w (hr.subset hwj)).mp heq.symm).symm
    · obtain ⟨i, hi⟩ : ∃ i : Bool, z ∈ C i := hz.elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      obtain ⟨l, hl⟩ : ∃ l : Bool, w ∈ C l := hwc.elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      let p := (c i).symm ⟨z, hi⟩
      let q := (c l).symm ⟨w, hl⟩
      have hp : (c i p : V2) = z := azf i _
      have hq : (c l q : V2) = w := azf l _
      have he : a l q = a i p := by rw [← ad6, ← ad6, hp, hq]; exact heq
      by_cases hli : l = i
      · subst l
        exact hq.symm.trans ((congrArg (fun v => (c i v : V2)) (ha i he)).trans hp)
      · have hnot : Disjoint (a l '' m9 L d) (a i '' m9 L d) := by
          cases l <;> cases i
          · exact False.elim (hli rfl)
          · exact cpw
          · exact cpw.symm
          · exact False.elim (hli rfl)
        exact False.elim (disjoint_left.mp hnot ⟨q, q.property, rfl⟩ ⟨p, p.property, he.symm⟩)
  have hKsub : K ⊆ D := union_subset
    (union_subset ((bER false).trans ball_subset_closedBall)
      ((bER true).trans ball_subset_closedBall)) sdiff_subset
  have mT0 (x : (S false ∪ S true : Set V2)) : jA x ∈ R ↔ (x : V2) ∈ R := by
    have hleft : jA x ∈ ball 0 1 := union_subset (bER false) (bER true)
      (hrA.subset (mem_range_self x))
    have hright : (x : V2) ∈ ball 0 1 := union_subset (bER false) (bER true) x.property
    exact iff_of_false (fun h => (ne_of_lt hleft) h) (fun h => (ne_of_lt hright) h)
  have hbd (x : K) : j x ∈ R ↔ (x : V2) ∈ R := by
    rcases x.property with hx | hx
    · rw [show j x = jA ⟨x, hx⟩ from cja b3y jA jB x hx]
      exact mT0 ⟨x, hx⟩
    · rw [show j x = jB ⟨x, hx⟩ from cwS b3y jA jB x hx]
  refine ⟨j, ⟨hKsub, hji, hjc, fun x => hKsub (hr.subset (mem_range_self x)),
    aas, hbd, eCR j hji hcov aas af9,
    e2r j hji hcov aas af9⟩, hr, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (cja b3y jA jB _ (Or.inl x.property)).trans
      (cja bY3 j0 j1 _ x.property)
  · intro x
    exact (cja b3y jA jB _ (Or.inr x.property)).trans
      (cwS bY3 j0 j1 _ x.property)
  · intro x
    exact cwS b3y jA jB _ x.property
  · have iFF := hH.symm
    obtain ⟨J0, hJ0, abh5⟩ := hH
    obtain ⟨J1, hJ1, abh6⟩ := iFF
    obtain ⟨_, K0, hK0, aGr⟩ := gVq (P false)
      (hP false) (amM false) (bh7 false)
    obtain ⟨_, K1, hK1, cVK⟩ := gVq (P true)
      (hP true) (amM true) (bh7 true)
    obtain ⟨KO, hKO, c5t⟩ := K0.a2f K1 hK0 hK1
    have abh7 : KO.space = O := by
      rw [c5t, aGr, cVK]
      ext x
      simp only [O, mem_inter_iff, mem_sdiff, mem_union, not_or]
      tauto
    have hid : fF (id : V2 → V2) O :=
      ⟨KO, hKO, abh7, fun _ _ => ⟨ContinuousAffineMap.id ℝ V2, fun _ _ => rfl⟩⟩
    exact dY5 b3y jA jB
      (dY5 bY3 j0 j1
        ⟨J0, hJ0, fun x => (abh5 x).symm⟩ ⟨J1, hJ1, fun x => (abh6 x).symm⟩)
      ⟨id, hid, fun _ => rfl⟩
end dO
end
section
open Set Metric Geometry wZ
open PoincareMT.aY.dO PoincareMT.aY.dO.aef
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem abh2
    {X : Type*} {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hI : I.vH) (b71 : Function.Injective I)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1) (cpM : Q.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (H : closure Q.inside ≃ₜ closure I.inside) (hH : H.f8)
    {L d : ℝ} (c : m9 L d ≃ₜ ↥(closure P.inside \ I.inside))
    (f g : V2 → X) (a : P2 → X)
    (ha : Function.Injective (fun p : m9 L d => a p))
    (aas : ∀ x : closure Q.inside, g (H x) = f x)
    (hout : EqOn g f (D \ P.inside))
    (ad6 : ∀ p : m9 L d, g (c p) = a p)
    (mD : ∀ x ∈ closure P.inside \ I.inside,
      ∀ y ∈ closure I.inside ∪ (D \ P.inside), g x = g y ↔ x = y) :
    ∃ j : (closure Q.inside ∪ (D \ P.inside) : Set V2) → V2,
      bnA f g _ j ∧
      (∀ x : closure Q.inside, j ⟨x, Or.inl x.property⟩ = (H x : V2)) ∧
      (∀ x : ↥(D \ P.inside), j ⟨x, Or.inr x.property⟩ = x) ∧
      (∃ J : V2 → V2, fF J (closure Q.inside ∪ (D \ P.inside)) ∧
        ∀ x : (closure Q.inside ∪ (D \ P.inside) : Set V2), J x = j x) := by
  classical
  obtain ⟨hcover, _, _, hIO, _, cMw, _⟩ :=
    gVp P I hP amM hI b71 bh7 hIP
  obtain ⟨_, _, _, bt4⟩ := cET Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ aOO (convex_ball _ _) cpM
  obtain ⟨_, _, _, csv⟩ := cET P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP amM (convex_ball _ _) bh7
  have hQO : Disjoint (closure Q.inside) (D \ P.inside) :=
    hIO.mono_left (hQI.trans subset_closure)
  let jA : closure Q.inside → V2 := fun x => H x
  let jB : ↥(D \ P.inside) → V2 := Subtype.val
  let j := bBt hQO jA jB
  have hrA : range jA = closure I.inside := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (H y).property
    · intro hx
      exact ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩
  have hrB : range jB = D \ P.inside := Subtype.range_val
  have hr : range j = closure I.inside ∪ (D \ P.inside) := by
    rw [c5d, hrA, hrB]
  have hji : Function.Injective j := dYP hQO
    (Subtype.val_injective.comp H.injective) Subtype.val_injective
    (by rwa [hrA, hrB])
  have hjc : Qg j := eCZ hQO isClosed_closure cMw
    (continuous_subtype_val.comp H.continuous) continuous_subtype_val
  have hcov : range j ∪ (closure P.inside \ I.inside) = D := by
    rw [hr]
    simpa only [union_assoc, union_left_comm, union_comm] using hcover
  have dI4 (x : (closure Q.inside ∪ (D \ P.inside) : Set V2)) : g (j x) = f x :=
    dYQ hQO aas (fun y => hout y.property) x
  have af9 : ∀ z ∈ closure P.inside \ I.inside, ∀ w ∈ D,
      g w = g z → w = z := by
    intro z hz w hw heq
    rcases hcov.symm.subset hw with hwj | hwc
    · exact ((mD z hz w (hr.subset hwj)).mp heq.symm).symm
    · let p := c.symm ⟨z, hz⟩
      let q := c.symm ⟨w, hwc⟩
      have hp : (c p : V2) = z := congrArg Subtype.val (c.apply_symm_apply _)
      have hq : (c q : V2) = w := congrArg Subtype.val (c.apply_symm_apply _)
      have he : a q = a p := by rw [← ad6, ← ad6, hp, hq]; exact heq
      exact hq.symm.trans ((congrArg (fun v => (c v : V2)) (ha he)).trans hp)
  have hmap (x : (closure Q.inside ∪ (D \ P.inside) : Set V2)) : j x ∈ D :=
    hcov.subset (Or.inl (mem_range_self x))
  have hbd (x : (closure Q.inside ∪ (D \ P.inside) : Set V2)) :
      j x ∈ R ↔ (x : V2) ∈ R := by
    rcases x.property with hx | hx
    · rw [show j x = jA ⟨x, hx⟩ from cja hQO jA jB x hx]
      have hleft : jA ⟨x, hx⟩ ∈ ball 0 1 :=
        csv (subset_closure (hIP (H ⟨x, hx⟩).property))
      have hright : (x : V2) ∈ ball 0 1 := bt4 hx
      exact iff_of_false (fun h => (ne_of_lt hleft) h) (fun h => (ne_of_lt hright) h)
    · rw [show j x = jB ⟨x, hx⟩ from cwS hQO jA jB x hx]
  refine ⟨j, ⟨union_subset (bt4.trans ball_subset_closedBall) sdiff_subset,
    hji, hjc, hmap, dI4, hbd,
    eCR j hji hcov dI4 af9,
    e2r j hji hcov dI4 af9⟩,
    (fun x => cja hQO jA jB _ x.property),
    (fun x => cwS hQO jA jB _ x.property), ?_⟩
  obtain ⟨J, hJ, aPL⟩ := hH
  obtain ⟨_, K, hK, hKs⟩ := gVq P hP amM bh7
  have hid : fF (id : V2 → V2) (D \ P.inside) :=
    ⟨K, hK, hKs, fun _ _ => ⟨ContinuousAffineMap.id ℝ V2, fun _ _ => rfl⟩⟩
  exact dY5 hQO jA jB
    ⟨J, hJ, fun x => (aPL x).symm⟩ ⟨id, hid, fun _ => rfl⟩
end dO
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aa8S
    {R : Set V3} (hR : Qe R) (dg8 : R.Nonempty)
    (he : j3 (fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph) R) :
    ∃ (K : SimplicialComplex ℝ V3) (s : Finset R)
      (L : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → V3),
      K.faces.Finite ∧ K.space = R ∧ L.faces.Finite ∧
      fF c (L.space ×ˢ I) ∧ InjOn c (L.space ×ˢ I) ∧
      MapsTo c (L.space ×ˢ I) R ∧
      (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
      (∀ z ∈ L.space ×ˢ I, c z ∈ frontier R ↔ z.2 = 0) ∧
      IsOpen ((Subtype.val : R → V3) ⁻¹' (c '' (L.space ×ˢ Ico (0 : ℝ) 1))) := by
  let e := fun _ : Unit ↦ (Homeomorph.refl V3).toOpenPartialHomeomorph
  have hid : ∀ j : Unit, k7 (id ∘ (e j).symm) (e j).target := by
    intro j
    exact adV (ContinuousAffineMap.id ℝ V3) isOpen_univ
  obtain ⟨K, _, _, hK, _, _, hKs, _, _, _⟩ :=
    OpenPartialHomeomorph.egO e he.cover continuous_id hid
      hR (fun _ _ _ _ h ↦ h) he.halfspace
  simp only [image_id] at hKs
  have hne : (interior R).Nonempty := closure_nonempty_iff.mp
    (he.aJn.symm ▸ dg8)
  obtain ⟨D, _, hDR, ⟨b⟩⟩ := he.iRl hne
  obtain ⟨s, L, HB, c, hL, hc, hi, lU, hbase, kZ, δ, hδ, aqC, _, hopen⟩ :=
    gQ6 hR he (hDR.trans interior_subset) b
      isOpen_univ (fun _ _ ↦ mem_univ _)
  let E := s → ℝ × V3
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨T, hT, hTs, _⟩ := L.bwJ J hL hJ
  rw [hJs] at hTs
  have apZ : fF c (L.space ×ˢ I) := by
    have h := (hTs.symm ▸ hc).dIF he.compatible T hT ()
      (fun _ _ ↦ mem_univ _)
    exact hTs ▸ h
  let a : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (δ • (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have axv (z : E × ℝ) : a z = (z.1, δ * z.2) := rfl
  have aFg : MapsTo a (L.space ×ˢ I) (L.space ×ˢ I) := by
    intro z hz
    exact ⟨hz.1, mul_nonneg hδ.le hz.2.1, by
      change δ * z.2 ≤ 1
      nlinarith [hz.2.2]⟩
  have a3w : fF a (L.space ×ˢ I) :=
    hTs ▸ (T.wY a).afb hT
  let d : E × ℝ → V3 := c ∘ a
  have dXx : fF d (L.space ×ˢ I) := apZ.comp a3w aFg
  have aSG (z : E × ℝ) : d z = c (z.1, δ * z.2) := rfl
  have hMZ : InjOn d (L.space ×ˢ I) := by
    intro z hz w hw hzw
    have hsub := congrArg Subtype.val (hi.injective
      (a₁ := ⟨a z, aFg hz⟩) (a₂ := ⟨a w, aFg hw⟩) hzw)
    have hfst := congrArg Prod.fst hsub
    have hsnd := congrArg Prod.snd hsub
    apply Prod.ext
    · exact hfst
    · exact (mul_left_cancel₀ hδ.ne' hsnd)
  have iSo : d '' (L.space ×ˢ Ico (0 : ℝ) 1) =
      c '' (L.space ×ˢ Ico (0 : ℝ) δ) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨a z, ⟨hz.1, mul_nonneg hδ.le hz.2.1,
        by change δ * z.2 < δ; nlinarith [hz.2.2]⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(z.1, z.2 / δ), ⟨hz.1, div_nonneg hz.2.1 hδ.le,
        (div_lt_one hδ).mpr hz.2.2⟩, ?_⟩
      rw [aSG]
      congr 1
      apply Prod.ext
      · rfl
      · dsimp
        field_simp
  refine ⟨K, s, L, HB, d, hK, hKs, hL, dXx, hMZ,
    fun _ hz ↦ lU (aFg hz), ?_, ?_, ?_⟩
  · intro x
    simpa only [aSG, mul_zero] using hbase x
  · intro z hz
    have h := kZ ⟨a z, aFg hz⟩
    change d z ∈ frontier R ↔ δ * z.2 = 0 at h
    exact h.trans (mul_eq_zero.trans (or_iff_right hδ.ne'))
  · rw [iSo]
    exact hopen δ hδ le_rfl
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem aa5k
    {F X ι I : Type*} [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    [Qb X] [Finite I] (e : ι → Qa X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {f : V2 → X} {Z : Set X} {base : Z} {H : Subgroup (FundamentalGroup Z base)} [H.Normal]
    (hf : e5 e f D2)
    (rim : C(Q2, Z)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ H)
    (c : Bool → P2 → V2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {τ : C3 → X} (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    {R : Set X} (hfR : MapsTo f D2 R) (hτR : MapsTo τ iG R)
    (f8S : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (iRF : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (U : I → Set V2) (mate : I → I)
    (ae4 : aac f D2 → aac f D2)
    (hcover : ⋃ i, U i = aac f D2)
    (hcompact : ∀ i, Qe (U i)) (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (bYS : ∀ x : aac f D2, f x = f (ae4 x))
    (hne : ∀ x : aac f D2, (x : V2) ≠ ae4 x)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    (avi : ∀ (i : I) (x : aac f D2),
      (x : V2) ∈ U i → (ae4 x : V2) ∈ U (mate i))
    (a b : I) (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    ∃ (D : cEH f Z base H c τ (1 / 4))
      (P : bG8 e D) (g : V2 → X)
      (rho : Path D.E0.c D.E0.c),
      e5 e g D2 ∧ (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ t : I01, (rho t : X) = g (acZ t)) ∧
      P.whisker.auX rho ∉ H ∧
      aQS g D2 Q2 < aQS f D2 Q2 ∧
      aTY g D2 Q2 ≤ aTY f D2 Q2 ∧
      MapsTo g D2 R ∧ (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
        g x = g y → g x = g z → x ≠ y → x ≠ z → y = z) ∧
      ((g = P.gU ∧ rho = P.RU) ∨ (g = P.gV ∧ rho = P.RV)) := by
  obtain ⟨D, P, g, rho, hg, kZ, lW, hout, atG⟩ :=
    aa5l e lV hf rim fq aFh abY
      c apZ hci hcS hcQ hdisj hτ h0 h1 hfZ hτZ
  have aKZ := P.aa4W hci hcS hcQ hdisj hτi kL h0 h1 hfZ
    U mate ae4 hcover hcompact hconn hpairwise bYS hne hunique avi a b ha hb
  have hcount : aQS g D2 Q2 < aQS f D2 Q2 ∧
      aTY g D2 Q2 ≤ aTY f D2 Q2 := by
    rcases atG with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact aKZ.1
    · exact aKZ.2
  obtain ⟨hRU, hRV, hFU, hFV⟩ := P.aa4X hfR hτR f8S iRF hfZ hτZ
  have iRT := P.aa4Z hτi kL h0 h1 hfZ ae4 hunique
  have apj : MapsTo g D2 R ∧ (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
        g x = g y → g x = g z → x ≠ y → x ≠ z → y = z) := by
    rcases atG with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hRU, hFU, iRT.1⟩
    · exact ⟨hRV, hFV, iRT.2⟩
  exact ⟨D, P, g, rho, hg, kZ, lW, hout, hcount.1, hcount.2,
    apj.1, apj.2.1, apj.2.2, atG⟩
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe v w z
open Set Metric Geometry
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {G : Type v} {M : Type w} {ι : Type z}
  [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
omit [Qc G] [Qd ℝ G] [FiniteDimensional ℝ G] [DecidableEq G] in
theorem Stage.aa3K (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : Qe N)
    (heN : PoincareMT.aY.j3 st.charts N) (hNR : N ⊆ st.projection ⁻¹' R)
    {wS : Set M} (bUO : wS ⊆ frontier R) {j : V2 → st.Carrier}
    (hj : e5 st.charts j D)
    (bQV : Topology.IsEmbedding (fun x : D => j x))
    (hjB : MapsTo j D (frontier N)) (rim : C(Q, wS))
    (lW : ∀ x : Q, st.projection (j x) = (rim x : M)) :
    ∃ k : V2 → st.Carrier, e5 st.charts k D ∧
      Topology.IsEmbedding (fun x : D => k x) ∧
      MapsTo k D (st.projection ⁻¹' R) ∧ EqOn k j Q ∧
      (∀ x : Q, st.projection (k x) = (rim x : M)) ∧
      ∀ x : D, k x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q := by
  obtain ⟨k, hk, hki, hkN, hfix, kZ⟩ :=
    aa3r hN heN hj bQV hjB
  have brK (x : Q) : st.projection (k x) = (rim x : M) := by
    rw [hfix x.property]
    exact lW x
  refine ⟨k, hk, hki, fun x hx => hNR (hkN hx), hfix, brK, ?_⟩
  intro x
  constructor
  · intro cW
    by_contra hxQ
    have hxN : k x ∈ interior N :=
      (mem_interior_iff_notMem_frontier (hkN x.property)).mpr
        (fun h => hxQ ((kZ x).mp h))
    exact cW.2 (interior_mono hNR hxN)
  · intro hxQ
    rw [st.bNu R]
    change st.projection (k x) ∈ frontier R
    rw [brK ⟨x, hxQ⟩]
    exact bUO (rim ⟨x, hxQ⟩).property
theorem Stage.aa3C (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : Qe N)
    (heN : PoincareMT.aY.j3 st.charts N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (wS : Set M) (bUO : wS ⊆ frontier R) (gamma : C(Q, wS))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space))
    (F : st.Carrier → G)
    (akw : ∀ i, k7 (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (dgY : N ≃ₜ K.space) (g : G → N)
    (hJF : ∀ x : N, (dgY x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (dgY.symm z : st.Carrier))
    (abw : e5 st.charts (fun z => (g z : st.Carrier)) K.space)
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qa st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [Qb Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    {base : wS} (p : Path base (gamma ajf))
    (J : Subgroup (FundamentalGroup wS base))
    (abY : p.auX (acZ.map gamma.continuous) ∉ J) :
    ∃ (j : V2 → st.Carrier) (rim : C(Q, wS)) (q : Path base (rim ajf)),
      e5 st.charts j D ∧
      Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D (st.projection ⁻¹' R) ∧
      (∀ x : Q, st.projection (j x) = (rim x : M)) ∧
      (∀ x : D, j x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q) ∧
      q.auX (acZ.map rim.continuous) ∉ J := by
  obtain ⟨j, rim, q, hj, hji, hjB, lW, _, hout⟩ :=
    st.aa3t hSD hN.isClosed hDN hNR
      wS bUO gamma hpair a H ha F akw K A hK hAK kL dgY g hJF hg abw
      hAs ac6 yP p J abY
  obtain ⟨k, hk, hki, hkR, _, brK, aRx⟩ :=
    st.aa3K hN heN hNR bUO hj hji hjB rim lW
  exact ⟨k, rim, q, hk, hki, hkR, brK, aRx, hout⟩
end Geometry.aaU
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem aboq
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (G : ∀ j, oN ≃ₜ (K.m6 (s j)).space)
    (hG : ∀ j, (G j).f8) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G j x : E) ∈ a8p (K.m6 (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {eiG : Set E} (aGs : Icc (0 : ℝ) 1 ≃ₜ eiG) (bNg : aGs.f8)
    (gaE : (K.m6 {(v : E)}).space ∩ (M arc).space ⊆ eiG) :
    let D := (M reg).m6 {(v : E)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let aligned := fun j => (azU (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (a06 : Bool),
      let index := fun j : Bool => if a06 then !j else j
      ∃ (aQT : ∀ i sign,
          ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign)
        (map : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space),
        map.f8 ∧ (∀ i sign, (aQT i sign).f8) ∧
        (∀ i sign (x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ))),
          (map ⟨x, axu i sign x.property.1, x.property.2⟩ : E) =
            aQT i sign x) ∧
        (∀ j (x : oN),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) = aligned (index j) x) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), axu 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ ahI eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0} := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let Z := V.space ∩ (M arc).space
  obtain ⟨α, β, hlt, hsub, a06, aQT, dhc, abl7, e23⟩ :=
    abls hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB v bc5 wD s hs hcard hvs
      hdisj G hG eta hQ hcenter aGs bNg gaE
  let coords := fun (i : Fin 2) (z : E) => B v (g z) i.castSucc
  let ab0 := fun eps delta : Bool => D.space ∩ {z | ∀ i : Fin 2,
    if (![eps, delta] i) then 0 ≤ coords i z else coords i z ≤ 0}
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ coords i.rev z else coords i.rev z ≤ 0}
  obtain ⟨cD6, aIK⟩ := gaF S K (fun z => (g z : X))
    M hMK reg arc sheet hreg afn aer v (B v) (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  have bKj (eps delta : Bool) : ab0 eps delta =
      a8p D.space coords (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have bzd (i : Fin 2) (sign : Bool) : face i sign =
      cw3 D.space coords (fun _ => true) i sign := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (cD6 i z hz.1).mp hz.2.1, hz.2.2⟩,
      fun hz => ⟨hz.1, (cD6 i z hz.1).mpr hz.2.1, hz.2.2⟩⟩
  have cEP : {z | z ∈ D.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := aIK
  have aDG (eps delta : Bool) :
      ab0 eps delta ∩ ab0 eps (!delta) = face 1 eps ∧
      ab0 eps delta ∩ ab0 (!eps) delta = face 0 delta ∧
      ab0 eps delta ∩ ab0 (!eps) (!delta) = Z := by
    have h := dJf D.space coords (fun _ => true) eps delta
    rw [bKj, bKj, bKj, bKj, bzd, bzd, ← cEP]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have cpv (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [bzd, bzd, ← cEP]
    exact (dJf D.space coords (fun _ => true) eps delta).2.2.2
  have dqK : (⋃ eps, ⋃ delta, ab0 eps delta) = D.space := by
    simp only [bKj]
    exact kjz D.space coords (fun _ => true)
  choose maps eh1 eh2 f9t eh3 mUS using
    fun eps delta => e23 ![eps, delta]
  have h0 (eps delta : Bool) (x : ↥(afy 0 delta ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (bgr eps delta).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩ : E) = aQT 0 delta x :=
    eh2 eps delta 0 x
  have h1 (eps delta : Bool) (x : ↥(afy 1 eps ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (maps eps delta ⟨x, (bgr eps delta).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩ : E) = aQT 1 eps x :=
    eh2 eps delta 1 x
  obtain ⟨map, hmap, aas, hmem⟩ := kjA α β ab0 face Z D.space
    aQT maps eh1 aDG cpv dqK h0 h1
      (fun t => (aGs ⟨t, hsub t.property⟩ : E)) eh3
  refine ⟨α, β, hlt, hsub, a06, aQT, map, hmap, dhc, ?_, ?_, ?_, hmem⟩
  · intro i sign x
    fin_cases i
    · exact (aas false sign ⟨x, (bgr false sign).1
        (Or.inr (Or.inl x.property.1)), x.property.2⟩).trans (h0 false sign x)
    · exact (aas sign false ⟨x, (bgr sign false).1
        (Or.inr (Or.inr x.property.1)), x.property.2⟩).trans (h1 sign false x)
  · intro j x
    obtain ⟨eps, oQ⟩ := mem_iUnion.mp x.property
    obtain ⟨delta, hx⟩ := mem_iUnion.mp oQ
    exact (aas eps delta ⟨(x, if j then (β : ℝ) else (α : ℝ)), hx,
      by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩).trans (f9t eps delta j ⟨x, hx⟩)
  · intro t
    exact (aas false false ⟨((0, 0), t), dJa, t.property⟩).trans
      (eh3 false false t)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem Step.aa1V
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    (old : aSq t R wS base aEH)
    (a b : D) (hab : a ≠ b) (bG7 : (a : V2) ∈ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {U : Set s.Carrier} (hU : IsOpen U)
    (haU : step.projection (step.inclusion (old.map a)) ∈ U) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qa s.Carrier V3)
      (J B P C₀ R₀ B₀ K K₀ L : SimplicialComplex ℝ V3)
      (q : V3 → V2) (ρ δ : ℝ),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ U ∩ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      closedBall (0 : V3) ρ ⊆ interior J.space ∧
      B.faces.Finite ∧ P.faces.Finite ∧ C₀.faces.Finite ∧
      B.space = (w.right.trans Q) '' (old.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧ P.space = B.space ∩ {z | (c z).1.1 = 0} ∧
      P.space = (w.right.trans Q) '' (old.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧ C₀.space = B.space \ ball (0 : V3) ρ ∧
      fF q B.space ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
      (∀ z ∈ B.space, old.map (q z) ∈ (w.right.trans Q).source ∧
        (w.right.trans Q) (old.map (q z)) = z) ∧
      (∀ x ∈ D, old.map x ∈ (w.right.trans Q).source →
        (w.right.trans Q) (old.map x) ∈ J.space → q ((w.right.trans Q) (old.map x)) = x) ∧
      (∀ z ∈ B.space, z ∈ P.space ↔ q z ∈ Rim) ∧
      R₀.faces.Finite ∧ R₀.aqi J ∧ B₀ ≤ R₀ ∧ B₀.space = B.space ∧
      B₀.n9 q ∧ K ≤ B₀ ∧ K.space = P.space ∧ K₀ ≤ K ∧
      K₀.space = P.space ∩ (C₀.space ∪ frontier J.space) ∧
      (∀ face ∈ K.faces, (∀ v ∈ face, v ∈ K₀.vertices) → face ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).1.1 = 0 ∧ (c z).2 = 0} ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space C₀.space ε,
        R₀.n9 (H.map 1) ∧
        (∀ u z, (c (H.map u z)).1.1 = (c z).1.1) ∧
        (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
          (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
          ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
        (∀ v ∈ K.vertices,
          (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
        (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
          face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ B₀.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) →
          ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
          affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) =
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
                  c.toContinuousLinearMap)).ker.toAffineSubspace ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
              (convexHull ℝ (other : Set V3))) ∧
        ∃ bpq aFk : SimplicialComplex ℝ V3,
          bpq.faces.Finite ∧ aFk.faces.Finite ∧ aFk ≤ bpq ∧ K₀ ≤ aFk ∧
          bpq.faces = (fun face => face.image (H.map 1)) '' B₀.faces ∧
          aFk.faces = (fun face => face.image (H.map 1)) '' K.faces ∧
          aFk.vertices = H.map 1 '' K.vertices ∧
          bpq.space = H.map 1 '' B.space ∧ aFk.space = H.map 1 '' P.space ∧
          bpq.n9 (q ∘ (H.map 1).symm) ∧
          InjOn (q ∘ (H.map 1).symm) bpq.space ∧
        ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (new : aSq t R wS base aEH)
          (eta : old.rim.Homotopy new.rim),
          Qg (fun z : I × t.Carrier => G z.1 z.2) ∧
          Qg (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' C₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
            (G u) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
            (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
          (∀ x, new.map x = G 1 (old.map x)) ∧
          new.aFh = old.aFh.trans (eta.evalAt ajf) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' B.space ∧
          (w.right.trans Q) '' (new.map '' Rim ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
            (first : Z.space ≃ₜ E.space),
            Z.faces.Finite ∧ E.faces.Finite ∧
            Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
              step.projection (step.inclusion (new.map z.1)) =
                step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
            E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
              step.projection (step.inclusion (new.map x)) =
                step.projection (step.inclusion (new.map y))} ∧
            first.f8 ∧ first.symm.f8 ∧
            ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  let p := step.projection ∘ step.inclusion
  obtain ⟨dhu, iVC, bUO⟩ := mXr hF hopen
  have haF : t.projection (old.map a) ∈ wS := by
    rw [old.brW ⟨a, bG7⟩]
    exact (old.rim ⟨a, bG7⟩).property
  have mZg : p (old.map a) ∈ s.projection ⁻¹' dhu := by
    change s.projection (step.projection (step.inclusion (old.map a))) ∈ dhu
    rw [← step.bKi]
    exact (bUO.subset haF).2
  obtain ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, akn, bfn, _, oq,
    kZ, aKo⟩ := step.rah he old.afd
      old.embedding old.inside old.bYU a b hab hpair
      (hU.inter (iVC.preimage s.projection.continuous)) ⟨haU, mZg⟩
  have hQw : Q.source ⊆ w.target := fun _ hz => (hQW hz).2
  obtain ⟨wD, cW, aer⟩ :
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      (∀ y ∈ Q.source, y ∈ p '' (old.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) := by
    rcases oq with ⟨hinterior, _⟩ | fq
    · exact ((kZ a).mpr bG7).2 (hinterior haQ) |>.elim
    · exact fq
  have bPz : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  have b26 : ∃ J : SimplicialComplex ℝ V3,
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space := by
    obtain ⟨d, T, hd, _, hTs, hTQ, _, _⟩ :=
      SimplicialComplex.ef5 Q.open_target bPz
    let u : V3 := fun _ => -d
    let v : V3 := fun _ => d
    have hu : u ∈ closedBall (0 : V3) (3 * d) := by
      simp only [mem_closedBall, dist_zero_right, u, pi_norm_const, Real.norm_eq_abs, abs_neg]
      rw [abs_of_pos hd]
      linarith
    have hv : v ∈ closedBall (0 : V3) (3 * d) := by
      simpa only [u, v, mem_closedBall, dist_zero_right, pi_norm_const,
        Real.norm_eq_abs, abs_neg] using hu
    have w8 (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
        AffineMap.lineMap u v z ∈ Q.target := by
      apply hTQ
      rw [hTs]
      exact (convex_closedBall (0 : V3) (3 * d)).segment_subset hu hv
        (lineMap_mem_segment ℝ u v hz)
    have huv : u ≠ v := by
      intro h
      have h' := congrFun h (0 : Fin 3)
      change -d = d at h'
      linarith
    have hu0 : u ≠ 0 := by
      intro h
      have h' := congrFun h (0 : Fin 3)
      change -d = 0 at h'
      linarith
    have hv0 : v ≠ 0 := by
      intro h
      have h' := congrFun h (0 : Fin 3)
      change d = 0 at h'
      exact hd.ne' h'
    have huQ : u ∈ Q.target := by simpa using w8 0 (by simp)
    have hvQ : v ∈ Q.target := by simpa using w8 1 (by simp)
    have hun : Q.symm u ∉ ({Q.symm 0} : Set s.Carrier) :=
      fun h => hu0 (Q.symm.injOn huQ bPz h)
    have hvn : Q.symm v ∉ ({Q.symm 0} : Set s.Carrier) :=
      fun h => hv0 (Q.symm.injOn hvQ bPz h)
    obtain ⟨_, _, _, _, J, _, _, _, _, _, hJ, _, hcv, hJQ, _, kS, _, _, _⟩ :=
      PoincareMT.aY.kdc (by simp) Q
        isClosed_singleton Q.open_source u v huv w8 hun hvn
        (fun z hz => Q.map_target (w8 z ⟨hz.1.le, hz.2.le⟩))
    have hmid : AffineMap.lineMap u v (1 / 2 : ℝ) = 0 := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      change (1 - (1 / 2 : ℝ)) * (-d) + (1 / 2 : ℝ) * d = 0
      ring
    refine ⟨J, hJ, hcv, hJQ, ?_⟩
    have h := (kS (1 / 2) (by norm_num) (by rw [hmid]; rfl)).2
    simpa only [hmid] using h
  obtain ⟨J, hJ, hcv, hJQ, bQY⟩ := b26
  obtain ⟨B, q, hB, hBs, hq, hqi, hqD, hright, hleft, _⟩ := aKo J hJ hJQ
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
  have gaT (z : V3) (hz : z ∈ B.space) : z ∈ P.space ↔ q z ∈ Rim := by
    have hzT := hright z hz
    have arA := cW (p (old.map (q z))) (by
      have h := hzT.1.2
      change w.right (old.map (q z)) ∈ Q.source at h
      rwa [congrFun w.arF] at h)
    have hzero : height z = 0 ↔ q z ∈ Rim := by
      change (c z).1.1 = 0 ↔ _
      have bwr : Q (p (old.map (q z))) = z := (hTp _).symm.trans hzT.2
      simpa only [bwr] using arA.symm.trans (kZ ⟨q z, hqD hz⟩)
    rw [hPs]
    exact (and_iff_right hz).trans hzero
  have hPr : P.space = T '' (old.map '' Rim ∩ T.source) ∩ J.space := by
    apply Subset.antisymm
    · intro z hz
      have hzB := hPB hz
      exact ⟨⟨old.map (q z),
        ⟨mem_image_of_mem old.map ((gaT z hzB).mp hz), (hright z hzB).1⟩,
        (hright z hzB).2⟩, hBJ hzB⟩
    · rintro z ⟨⟨x, ⟨⟨u, hu, rfl⟩, huT⟩, huz⟩, hzJ⟩
      have huD := sphere_subset_closedBall hu
      have hzB : z ∈ B.space := hBs.symm.subset
        ⟨⟨old.map u, ⟨mem_image_of_mem old.map huD, huT⟩, huz⟩, hzJ⟩
      apply (gaT z hzB).mpr
      have hqz : q z = u := by
        rw [← huz]
        exact hleft u huD huT (huz.symm ▸ hzJ)
      exact hqz.symm ▸ hu
  obtain ⟨radius, aao, abo3⟩ := Metric.isOpen_iff.mp isOpen_interior 0 bQY
  let ρ := radius / 2
  have hρ : 0 < ρ := half_pos aao
  have hclosed : closedBall (0 : V3) ρ ⊆ interior J.space :=
    (closedBall_subset_ball (half_lt_self aao)).trans abo3
  have hball : ball (0 : V3) ρ ⊆ interior J.space :=
    ball_subset_closedBall.trans hclosed
  let A (i : Fin 3 × Bool) : V3 →ᵃ[ℝ] ℝ :=
    if i.2 then AffineMap.const ℝ V3 ρ - (LinearMap.proj i.1).toAffineMap
    else AffineMap.const ℝ V3 ρ + (LinearMap.proj i.1).toAffineMap
  choose L₀ hL₀ iUg using fun i : Fin 3 × Bool =>
    B.bKa hB {A i}
  obtain ⟨C₀, hC₀, mPM, _⟩ := SimplicialComplex.bcW L₀ hL₀
  have ad6 : C₀.space = B.space \ ball (0 : V3) ρ := by
    rw [mPM]
    ext x
    simp only [mem_iUnion, iUg, mem_inter_iff, mem_ofPred_eq,
      Finset.mem_singleton, forall_eq, mem_sdiff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨i, b⟩, hxB, hxA⟩
      refine ⟨hxB, fun hxnorm => ?_⟩
      have hi := (pi_norm_lt_iff hρ).mp hxnorm i
      rw [Real.norm_eq_abs, abs_lt] at hi
      cases b with
      | false =>
        have hxa : ρ + x i ≤ 0 := by
          simpa only [A, Bool.false_eq_true, if_false, AffineMap.coe_add, Pi.add_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
      | true =>
        have hxa : ρ - x i ≤ 0 := by
          simpa only [A, if_true, AffineMap.coe_sub, Pi.sub_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
    · rintro ⟨hxB, hxnorm⟩
      have hn : ¬ ∀ i : Fin 3, ‖x i‖ < ρ :=
        fun h => hxnorm ((pi_norm_lt_iff hρ).mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hi' : ¬ (-ρ < x i ∧ x i < ρ) := by
        simpa only [Real.norm_eq_abs, abs_lt] using hi
      by_cases hn : x i ≤ -ρ
      · refine ⟨(i, false), hxB, ?_⟩
        change ρ + x i ≤ 0
        linarith
      · refine ⟨(i, true), hxB, ?_⟩
        change ρ - x i ≤ 0
        have hp : ρ ≤ x i := le_of_not_gt (fun h => hi' ⟨lt_of_not_ge hn, h⟩)
        linarith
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
    brl, aw5, kL, hL, hLs, δ, hδ, aby, cpz⟩ := cvy
  have klv : B₀.n9 q :=
    (show B₀.n9 u from fun face n8 =>
      (iVD.a50 huN) face (fwx n8)).congr
        (fun x hx => huq (dTf.subset hx))
  have abo4 : InjOn q B₀.space := hqi.mono dTf.subset
  have oL : p ⁻¹' (Q.symm '' J.space) =
      (w.left.trans Q).symm '' J.space ∪ T.symm '' J.space := by
    have ajQ (V : Qa t.Carrier s.Carrier)
        (hV : (V : t.Carrier → s.Carrier) = p) (ht : V.target = w.target)
        {z : V3} (hz : z ∈ J.space) :
        p ((V.trans Q).symm z) = Q.symm z :=
      (congrFun hV _).symm.trans
        (V.right_inv (ht.symm.subset (hQw (Q.map_target (hJQ hz)))))
    ext x
    constructor
    · rintro ⟨z, hz, heq⟩
      have hxw := w.aS1.subset (heq ▸ hQw (Q.map_target (hJQ hz)))
      have kH (V : Qa t.Carrier s.Carrier)
          (hV : (V : t.Carrier → s.Carrier) = p) (hxV : x ∈ V.source) :
          x ∈ (V.trans Q).symm '' J.space := by
        refine ⟨z, hz, ?_⟩
        change V.symm (Q.symm z) = x
        rw [heq, ← congrFun hV x]
        exact V.left_inv hxV
      exact hxw.elim (fun hx => Or.inl (kH w.left w.aU2 hx))
        (fun hx => Or.inr (kH w.right w.arF hx))
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨z, hz, (ajQ w.left w.aU2 w.dIL hz).symm⟩
      · exact ⟨z, hz, (ajQ w.right w.arF w.bG6 hz).symm⟩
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
  refine ⟨w, c, Q, J, B, P, C₀, R₀, B₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, fun _ hz => ⟨(hQW hz).1.1, hQw hz⟩,
    akn, bfn, wD, cW, aer, hJ, hcv, hJQ, bQY,
    hρ, hball, hclosed, hB, hP, hC₀, hBs, hPs, hPr, ad6, hq, hqi, hqD,
    hright, hleft, gaT, hR₀, iVD.trans hNJ, fwx, dTf, klv,
    gV2, hKs, brl, aw5, kL, hL, hLs, oL, hδ, aby, ?_⟩
  intro ε hε
  obtain ⟨H, a18, ju, hsign, hzero, q7, mZj, _, arx⟩ := cpz ε hε
  have e3F : B₀.n9 (H.map 1) := fun face n8 => a18 face (fwx n8)
  have hHK : K.n9 (H.map 1) := fun face n8 => e3F face (gV2 n8)
  have hiB : InjOn (H.map 1) B₀.space := (H.map 1).injective.injOn
  have hiK : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let bpq := e3F.afc hiB
  let aFk := hHK.afc hiK
  have iVE : bpq.faces.Finite := e3F.apx hiB (hR₀.subset fwx)
  have f8g : aFk.faces.Finite :=
    hHK.apx hiK (hR₀.subset (gV2.trans fwx))
  have abo5 : aFk ≤ bpq := by
    intro face n8
    change face ∈ (hHK.afc hiK).faces at n8
    change face ∈ (e3F.afc hiB).faces
    rw [hHK.aq0 hiK] at n8
    rw [e3F.aq0 hiB]
    obtain ⟨mZk, mZl, rfl⟩ := n8
    exact ⟨mZk, gV2 mZl, rfl⟩
  have abo6 (u : I) (z : V3) (hz : z ∈ K₀.space) : H.map u z = z := by
    rcases (aw5.subset hz).2 with hzC | avH
    · exact H.a4Q u z hzC
    · exact H.outside u z avH.2
  have auI : K₀ ≤ aFk := hHK.f96 hiK brl (abo6 1)
  have abo7 : bpq.space = H.map 1 '' B.space := by
    rw [e3F.akX hiB, dTf]
  have fuL : aFk.space = H.map 1 '' P.space := by
    rw [hHK.akX hiK, hKs]
  have yQ : LeftInvOn (H.map 1).symm (H.map 1) B₀.space :=
    fun z _ => (H.map 1).symm_apply_apply z
  have mYv : bpq.n9 (q ∘ (H.map 1).symm) :=
    e3F.fuV klv hiB yQ
  have mYw : InjOn (q ∘ (H.map 1).symm) bpq.space :=
    e3F.gTO hiB abo4 yQ
  obtain ⟨G, hG, apS, aoQ, hGT, anQ, dgq, _, _, bEa, anu, _⟩ :=
    H.mXm J hJ T.symm hJT (hCB.trans (hBJ.trans hJT))
      t.charts t.compatible (fun k => (bfn k).2) j4
      (fun u z => by change 0 ≤ height (H.map u z) ↔ 0 ≤ height z; rw [ju])
      eia hsupport
  have oA (u : I) : EqOn (G u) (T.symm ∘ H.map u ∘ T) T.source := hGT u
  have bU0 (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply anQ u
    rintro ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp w.disjoint hx (T.map_target (hJT hz)).1
  obtain ⟨aWJ, eta, bwL, mYy, df0, eiw, b3k, bOA⟩ :=
    t.q1B G hG aoQ (anu 1)
      (fun u => (bEa u).1) (fun u => (bEa u).2.2)
      old.afd old.embedding old.inside old.bYU
      old.rim old.brW old.aFh aEH old.outside
  let new : aSq t R wS base aEH := {
    map := G 1 ∘ old.map
    rim := aWJ
    afd := bwL
    embedding := mYy
    inside := df0
    brW := b3k
    bYU := eiw
    aFh := old.aFh.trans (eta.evalAt ajf)
    outside := bOA }
  have hsource (u : I) (x : t.Carrier) : G u x ∈ T.source ↔ x ∈ T.source := by
    have hout (y : t.Carrier) (hy : y ∉ T.source) : G u y = y := by
      apply anQ u
      rintro ⟨z, hz, rfl⟩
      exact hy (T.map_target (hJT hz))
    constructor
    · intro hx
      by_contra hn
      exact hn (hout x hn ▸ hx)
    · intro hx
      by_contra hn
      have hfix := hout (G u x) hn
      have heq : G u x = x := (G u).injective hfix
      exact hn (heq.symm ▸ hx)
  have jU (u : I) (x : t.Carrier) (hx : x ∈ T.source) :
      T (G u x) = H.map u (T x) := by
    rw [oA u hx]
    change T (T.symm (H.map u (T x))) = H.map u (T x)
    apply T.right_inv
    by_cases hz : T x ∈ J.space
    · exact hJT ((H.carrier u).subset (mem_image_of_mem (H.map u) hz))
    · rw [H.outside u (T x) (fun h => hz (interior_subset h))]
      exact T.map_source hx
  have duz (u : I) (z : V3) : H.map u z ∈ J.space ↔ z ∈ J.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (H.carrier u).symm.subset hz
      exact (H.map u).injective heq ▸ hy
    · intro hz
      exact (H.carrier u).subset (mem_image_of_mem (H.map u) hz)
  have himage (A : Set V2) :
      T '' (new.map '' A ∩ T.source) ∩ J.space =
        H.map 1 '' (T '' (old.map '' A ∩ T.source) ∩ J.space) := by
    apply Subset.antisymm
    · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyT⟩, hyz⟩, hzJ⟩
      have hxy' : G 1 (old.map x) = y := hxy
      have hxT : old.map x ∈ T.source :=
        (hsource 1 _).mp ((congrArg (fun v => v ∈ T.source) hxy').mpr hyT)
      have heq : H.map 1 (T (old.map x)) = z :=
        (jU 1 _ hxT).symm.trans ((congrArg T hxy).trans hyz)
      exact ⟨T (old.map x),
        ⟨⟨old.map x, ⟨mem_image_of_mem old.map hx, hxT⟩, rfl⟩,
          (duz 1 _).mp (heq.symm ▸ hzJ)⟩, heq⟩
    · rintro z ⟨y, ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvT⟩, hvy⟩, hyJ⟩, rfl⟩
      have hxT : old.map x ∈ T.source := hxv.symm ▸ hvT
      have hxy : T (old.map x) = y := (congrArg T hxv).trans hvy
      refine ⟨⟨G 1 (old.map x), ⟨⟨x, hx, rfl⟩, (hsource 1 _).mpr hxT⟩, ?_⟩,
        (duz 1 _).mpr hyJ⟩
      rw [jU 1 _ hxT, hxy]
  obtain ⟨_, _, _, _, _, _, iVl, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨Source, axH, klw, _⟩, _⟩ := iVl
  have abo8 : e5 t.charts new.map Source.space := by
    rw [klw]
    exact new.afd
  have abo9 : IsEmbedding (fun x : Source.space => new.map x) :=
    new.embedding.comp (Homeomorph.setCongr klw).isEmbedding
  obtain ⟨Z, E, first, hZ, hE, hZs, hEs, fO, eCN, dt2⟩ :=
    step.kkZ Source axH abo8 abo9
  refine ⟨H, a18, ju, fun v hv hn u => (hsign v hv hn u).2,
    hzero, q7, mZj, arx,
    bpq, aFk, iVE, f8g, abo5, auI,
    e3F.aq0 hiB, hHK.aq0 hiK,
    hHK.aTS hiK, abo7, fuL,
    mYv, mYw, G, new, eta, hG, apS, aoQ, oA,
    anQ, dgq, bU0, bEa, anu, fun _ => rfl, rfl, ?_, ?_,
    Z, E, first, hZ, hE, ?_, ?_, fO, eCN, dt2⟩
  · rw [himage D, ← hBs]
  · rw [himage Rim, ← hPr]
  · simpa only [klw] using hZs
  · simpa only [klw] using hEs
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open scoped BigOperators
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem aboU
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.n9 q) (hi : InjOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    {p : V3} (hps : p ∈ convexHull ℝ (s : Set V3))
    (hint : q p ∈ interior (q '' K.space)) :
    ∃ a b : Finset V3, a ∈ K.faces ∧ b ∈ K.faces ∧
      a.card = 3 ∧ b.card = 3 ∧ s ⊆ a ∧ s ⊆ b ∧ a ≠ b ∧
      ∀ t ∈ K.faces, s ⊆ t → t ⊆ a ∨ t ⊆ b := by
  classical
  let N := hq.afc hi
  have hN : N.faces.Finite := hq.apx hi hK
  have hsN : s.image q ∈ N.faces :=
    (hq.aNm hi (K.subset_space hs)).mpr hs
  have hcard : (s.image q).card = Module.finrank ℝ V2 := by
    rw [Finset.card_image_iff.mpr (hi.mono (K.subset_space hs)), hs2]
    simp [Module.finrank_prod]
  have hqp : q p ∈ convexHull ℝ (s.image q : Set V2) := by
    rw [Finset.coe_image, ← hq.image_convexHull hs]
    exact mem_image_of_mem q hps
  have aboV : q p ∈ interior N.space := by
    rw [hq.akX hi]
    exact hint
  have hcount := N.coY
    hN hsN hcard ⟨q p, hqp, aboV⟩
  rw [hq.bYK hi hs,
    K.a7d, hs2] at hcount
  obtain ⟨a, b, hab, hset⟩ := ncard_eq_two.mp hcount
  have ha : a ∈ K.faces ∧ a.card = 3 ∧ s ⊆ a := by
    change a ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
    rw [hset]
    exact Or.inl rfl
  have hb : b ∈ K.faces ∧ b.card = 3 ∧ s ⊆ b := by
    change b ∈ {t | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}
    rw [hset]
    exact Or.inr rfl
  refine ⟨a, b, ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2, hab, ?_⟩
  intro t ht hst
  have ht3 : t.card ≤ 3 := by
    simpa [Module.finrank_prod] using hq.cwR hi ht
  have ht2 := Finset.card_le_card hst
  by_cases he : t.card = 2
  · have hst' : s = t := Finset.eq_of_subset_of_card_le hst (by omega)
    exact Or.inl (hst' ▸ ha.2.2)
  · have hmem : t ∈ {u | u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} := ⟨ht, by omega, hst⟩
    rw [hset] at hmem
    exact hmem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
      (fun h => Or.inr (h ▸ Finset.Subset.rfl))
private theorem aboW
    (K : SimplicialComplex ℝ V3) {s : Finset V3} (hs : s ∈ K.faces)
    (hs2 : s.card = 2) (ell : V3 →L[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : ell p = 0) (hne : ∃ v ∈ s, ell v ≠ 0) :
    ∃ u v : V3, u ≠ v ∧ s = {u, v} ∧ ell u < 0 ∧ 0 < ell v ∧
      p ∈ segment ℝ u v := by
  classical
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  obtain ⟨w, hw, _hsum, hval⟩ :=
    (K.indep hs).e0Y hp
  have hwu := hw u (hsuv.symm ▸ Finset.mem_insert_self _ _)
  have hwv := hw v (hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have bqz : w u * ell u + w v * ell v = 0 := by
    have h := congrArg ell hval
    simpa only [hsuv, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul, hpzero] using h
  have hn : ell u ≠ 0 ∨ ell v ≠ 0 := by
    obtain ⟨z, hz, hzero⟩ := hne
    simp only [hsuv, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun h => Or.inl (h ▸ hzero)) (fun h => Or.inr (h ▸ hzero))
  have b7h : p ∈ segment ℝ u v := by
    simpa only [hsuv, Finset.coe_pair, convexHull_pair] using intrinsicInterior_subset hp
  by_cases hu : ell u < 0
  · have hv : 0 < ell v := by
      by_contra h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hwv.le (le_of_not_gt h)
      have h1 := mul_neg_of_pos_of_neg hwu hu
      linarith
    exact ⟨u, v, huv, hsuv, hu, hv, b7h⟩
  · have hv : ell v < 0 := by
      by_contra h
      have hu0 : 0 ≤ ell u := le_of_not_gt hu
      have hv0 : 0 ≤ ell v := le_of_not_gt h
      rcases hn with hn | hn
      · have h1 := mul_pos hwu (lt_of_le_of_ne hu0 (Ne.symm hn))
        have h0 := mul_nonneg hwv.le hv0
        linarith
      · have h1 := mul_pos hwv (lt_of_le_of_ne hv0 (Ne.symm hn))
        have h0 := mul_nonneg hwu.le hu0
        linarith
    have hu' : 0 < ell u := by
      by_contra h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hwu.le (le_of_not_gt h)
      have h1 := mul_neg_of_pos_of_neg hwv hv
      linarith
    exact ⟨v, u, huv.symm, hsuv.trans (Finset.pair_comm _ _), hv, hu',
      (segment_symm ℝ u v) ▸ b7h⟩
private theorem aboX
    (ell : V3 →L[ℝ] ℝ) {u v p : V3} (hu : ell u < 0) (hv : 0 < ell v)
    (hp : p ∈ segment ℝ u v) (hpzero : ell p = 0) :
    ∃ F : C3 ≃ᴬ[ℝ] V3, F 0 = p ∧
      (∀ z, ell (F z) = z.2) ∧ F.symm u = ((0, 0), ell u) ∧
      F.symm v = ((0, 0), ell v) := by
  have o8 : ell v - ell u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
  let d : V3 := (ell v - ell u)⁻¹ • (v - u)
  have hd : ell d = 1 := by
    simp only [d, map_smul, map_sub, smul_eq_mul, inv_mul_cancel₀ o8]
  have hell : ell.toLinearMap ≠ 0 := by
    intro h
    have h0 : ell d = 0 := by
      change ell.toLinearMap d = 0
      rw [h]
      rfl
    linarith
  have hker : Module.finrank ℝ ell.ker = 2 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    have hdim : Module.finrank ℝ V3 = 3 := by simp
    change Module.finrank ℝ ell.ker + 1 = Module.finrank ℝ V3 at h
    omega
  let e : V2 ≃ₗ[ℝ] ell.ker := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, hker])
  let L : C3 →ₗ[ℝ] V3 :=
    (ell.ker.subtype.comp e.toLinearMap).comp (LinearMap.fst ℝ V2 ℝ) +
      (LinearMap.snd ℝ V2 ℝ).smulRight d
  have hL (z : C3) : L z = (e z.1 : V3) + z.2 • d := rfl
  have ju (z : C3) : ell (L z) = z.2 := by
    have he0 : ell (e z.1 : V3) = 0 := (e z.1).property
    rw [hL, map_add, map_smul, he0, hd]
    simp
  have hi : Function.Injective L := by
    intro x y hxy
    have hlast : x.2 = y.2 := (ju x).symm.trans ((congrArg ell hxy).trans (ju y))
    have fO : (e x.1 : V3) = e y.1 := by
      have heq : (e x.1 : V3) + y.2 • d = (e y.1 : V3) + y.2 • d := by
        simpa only [hL, hlast] using hxy
      exact add_right_cancel heq
    exact Prod.ext (e.injective (Subtype.ext fO)) hlast
  have hsurj : Function.Surjective L := by
    intro x
    let y : ell.ker := ⟨x - ell x • d, by
      change ell (x - ell x • d) = 0
      rw [map_sub, map_smul, hd]
      simp⟩
    refine ⟨(e.symm y, ell x), ?_⟩
    rw [hL, e.apply_symm_apply]
    change x - ell x • d + ell x • d = x
    abel
  let A := (LinearEquiv.ofBijective L ⟨hi, hsurj⟩).toContinuousLinearEquiv
  let F := A.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 p)
  have hF (z : C3) : F z = L z + p := add_comm _ _
  have hFp : F 0 = p := by rw [hF, map_zero, zero_add]
  have f2U (z : C3) : ell (F z) = z.2 := by
    rw [hF, map_add, hpzero, add_zero, ju]
  obtain ⟨t, _ht, htp⟩ := (segment_eq_image_lineMap ℝ u v).subset hp
  have hvalue : u + t • (v - u) = p := by
    rw [AffineMap.lineMap_apply_module] at htp
    calc
      u + t • (v - u) = (1 - t) • u + t • v := by module
      _ = p := htp
  have dB4 : t * (ell v - ell u) = -ell u := by
    have h := congrArg ell hvalue
    rw [map_add, map_smul, map_sub, hpzero] at h
    change ell u + t * (ell v - ell u) = 0 at h
    linarith
  have eAK : t = -ell u * (ell v - ell u)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff o8).mpr dB4
  have mJ (r : ℝ) : F ((0, 0), r) = r • d + p := by
    rw [hF, hL]
    change (e (0 : V2) : V3) + r • d + p = r • d + p
    rw [map_zero]
    change (0 : V3) + r • d + p = r • d + p
    rw [zero_add]
  have ftl : F ((0, 0), ell u) = u := by
    rw [mJ, ← hvalue, eAK]
    dsimp only [d]
    module
  have iN5 : F ((0, 0), ell v) = v := by
    calc
      F ((0, 0), ell v) = F ((0, 0), ell u) + (ell v - ell u) • d := by
        rw [mJ, mJ]
        module
      _ = u + (v - u) := by
        rw [ftl]
        dsimp only [d]
        rw [smul_smul, mul_inv_cancel₀ o8, one_smul]
      _ = v := by abel
  refine ⟨F, hFp, f2U, ?_, ?_⟩
  · exact (congrArg F.symm ftl).symm.trans (F.symm_apply_apply _)
  · exact (congrArg F.symm iN5).symm.trans (F.symm_apply_apply _)
private theorem aboY
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset V3} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (ell : V3 →L[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : ell p = 0) (hne : ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  have hmax : ∀ t ∈ K.faces, s ⊆ t → t = s := by
    intro t ht hst
    exact (Finset.eq_of_subset_of_card_le hst (by simpa only [hs3] using hbound t ht)).symm
  obtain ⟨U, hU, hpU, hKU⟩ := K.eZ0 hK hs hmax hp
  have hpP : p ∈ affineSpan ℝ (s : Set V3) :=
    convexHull_subset_affineSpan (s := (s : Set V3)) (intrinsicInterior_subset hp)
  obtain ⟨v, hv, aom⟩ := hne
  obtain ⟨F, avB, csZ, cVo⟩ :=
    (affineSpan ℝ (s : Set V3)).eBV (by simp)
      (K.bzb hs hs3) ell.toAffineMap
      ⟨v, subset_affineSpan ℝ _ hv, p, hpP, by
        change ell v ≠ ell p
        rwa [hpzero]⟩ hpP
  let S : C3 ≃L[ℝ] C3 := {
    toFun := fun z => ((z.2, z.1.2), z.1.1)
    invFun := fun z => ((z.2, z.1.2), z.1.1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let A := F.symm.trans S.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let H := A.toHomeomorph.toOpenPartialHomeomorphOfImageEq
    (O ∩ U) (hO.inter hU) (A '' (O ∩ U)) rfl
  refine ⟨H, ⟨hpO, hpU⟩, fun _ hx => hx.1, ?_,
    adV A.toContinuousAffineMap H.open_source,
    adV A.symm.toContinuousAffineMap H.open_target, ?_, ?_⟩
  · change S (F.symm p) = 0
    rw [← avB, F.symm_apply_apply, map_zero]
  · intro x hx
    change x ∈ K.space ↔ (F.symm x).2 = 0
    exact (hKU x hx.2).trans (by simpa only [F.apply_symm_apply] using cVo (F.symm x))
  · intro x _
    change ell x = (F.symm x).1.1
    have hh := csZ (F.symm x)
    change ell (F (F.symm x)) = ell p + (F.symm x).1.1 at hh
    simpa only [F.apply_symm_apply, hpzero, zero_add] using hh
private theorem aboZ
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.n9 q) (hi : InjOn q K.space)
    {s : Finset V3} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (ell : V3 →L[ℝ] ℝ) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V3)))
    (hpzero : ell p = 0) (hne : ∃ v ∈ s, ell v ≠ 0)
    (hint : q p ∈ interior (q '' K.space))
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  classical
  obtain ⟨u, v, _huv, hsuv, hu, hv, b7h⟩ :=
    aboW K hs hs2 ell hp hpzero hne
  obtain ⟨a, b, ha, hb, ha3, hb3, hsa, hsb, hab, k9⟩ :=
    aboU K hK hq hi hs hs2 (intrinsicInterior_subset hp) hint
  obtain ⟨U, hU, hpU, hKU⟩ :=
    K.dXP hK hs ha hb k9 hp
  obtain ⟨F, avB, csZ, hFu, hFv⟩ := aboX ell hu hv b7h hpzero
  obtain ⟨w, hws, hwa⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsa, by omega⟩
  obtain ⟨z, hzs, hzb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hsb, by omega⟩
  have mJ (r : ℝ) : F ((0, 0), r) ∈ affineSpan ℝ (s : Set V3) := by
    rw [hsuv, Finset.coe_pair]
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨(r - ell u) / (ell v - ell u), ?_⟩
    apply F.symm.injective
    have w8 : F.symm (AffineMap.lineMap u v ((r - ell u) / (ell v - ell u))) =
        AffineMap.lineMap (F.symm u) (F.symm v) ((r - ell u) / (ell v - ell u)) :=
      F.symm.toAffineEquiv.apply_lineMap _ _ _
    rw [w8, hFu, hFv, F.symm_apply_apply]
    have o8 : ell v - ell u ≠ 0 := (sub_pos.mpr (hu.trans hv)).ne'
    ext <;> simp only [AffineMap.lineMap_apply_module, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero, add_zero]
    field_simp [o8]
    ring
  have hnonzero {t : Finset V3} (ht : t ∈ K.faces) {r : V3}
      (hrs : r ∉ s) (hrt : insert r s = t) : (F.symm r).1 ≠ 0 := by
    intro hr
    have mHH : r ∈ affineSpan ℝ (s : Set V3) := by
      have he : F ((0, 0), (F.symm r).2) = r := by
        change F ((0 : V2), (F.symm r).2) = r
        rw [← hr]
        exact F.apply_symm_apply r
      exact he ▸ mJ (F.symm r).2
    have hrt' : r ∈ t := hrt ▸ Finset.mem_insert_self r s
    have hst : s ⊆ t := hrt ▸ Finset.subset_insert r s
    have himage : Subtype.val '' {x : t | (x : V3) ∈ s} = (s : Set V3) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, hst hx⟩, hx, rfl⟩
    exact hrs ((K.indep ht).mem_affineSpan_iff ⟨r, hrt'⟩
      {x : t | (x : V3) ∈ s} |>.mp (himage.symm ▸ mHH))
  have hw := hnonzero ha hws hwa
  have hz := hnonzero hb hzs hzb
  have ftm (S : Set V3) : F.symm '' convexHull ℝ S =
      convexHull ℝ (F.symm '' S) := F.symm.toAffineEquiv.toAffineMap.image_convexHull S
  have jU (r : V3) : F.symm '' convexHull ℝ (↑(insert r s) : Set V3) =
      convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v), F.symm r} : Set C3) := by
    rw [ftm]
    simp only [Finset.coe_insert, hsuv, Finset.coe_singleton, image_insert_eq,
      image_singleton, hFu, hFv]
    congr 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have habs : a ∩ b = s := by
    have hle : (a ∩ b).card ≤ 2 := by
      by_contra hn
      have he : a ∩ b = a :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hab' : a ⊆ b := he ▸ Finset.inter_subset_right
      exact hab (Finset.eq_of_subset_of_card_le hab' (by omega))
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hsa hsb) (by omega)).symm
  have iN6 : F.symm '' convexHull ℝ (s : Set V3) ⊆ {x : C3 | x.1 = 0} := by
    rw [ftm]
    simp only [hsuv, Finset.coe_pair, image_insert_eq, image_singleton, hFu, hFv]
    apply convexHull_min
    · rintro x (rfl | rfl) <;> rfl
    · exact (convex_singleton (0 : V2)).linear_preimage (LinearMap.fst ℝ V2 ℝ)
  have wL {t : Finset V3} {x : C3}
      (hx : x ∈ F.symm '' convexHull ℝ (t : Set V3)) :
      F x ∈ convexHull ℝ (t : Set V3) := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa only [F.apply_symm_apply] using hy
  have hinter (x : C3)
      (hxa : x ∈ convexHull ℝ ({(0, ell u), (0, ell v), F.symm w} : Set C3))
      (hxb : x ∈ convexHull ℝ ({(0, ell u), (0, ell v), F.symm z} : Set C3)) :
      x.1 = 0 := by
    have hxA : F x ∈ convexHull ℝ (a : Set V3) := hwa ▸ wL ((jU w).symm.subset hxa)
    have hxB : F x ∈ convexHull ℝ (b : Set V3) := hzb ▸ wL ((jU z).symm.subset hxb)
    have hxS : F x ∈ convexHull ℝ (s : Set V3) := by
      rw [← habs, Finset.coe_inter, ← K.convexHull_inter_convexHull ha hb]
      exact ⟨hxA, hxB⟩
    exact iN6 ⟨F x, hxS, F.symm_apply_apply x⟩
  obtain ⟨T, aGz, hTO, hT0, aw1, iN7, eBX⟩ :=
    mHI hw hz hu hv
      (F.symm w).2 (F.symm z).2 hinter
      (F.symm.toHomeomorph.isOpenMap _ (hO.inter hU))
      ⟨p, ⟨hpO, hpU⟩, by
        change F.symm p = 0
        rw [← avB, F.symm_apply_apply]⟩
  let H := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans T
  have hsource (x : V3) : x ∈ H.source ↔ F.symm x ∈ T.source := by
    change x ∈ univ ∩ F.symm ⁻¹' T.source ↔ _
    exact and_iff_right (mem_univ x)
  have bE5 {x : V3} (hx : x ∈ H.source) : x ∈ O ∩ U := by
    obtain ⟨y, hy, he⟩ := hTO ((hsource x).mp hx)
    exact F.symm.injective he ▸ hy
  refine ⟨H, (hsource p).mpr (by rw [← avB, F.symm_apply_apply]; exact aGz),
    fun _ hx => (bE5 hx).1, ?_, ?_, ?_, ?_, ?_⟩
  · change T (F.symm p) = 0
    rw [← avB, F.symm_apply_apply, hT0]
  · exact aw1.1.comp
      (adV F.symm.toContinuousAffineMap isOpen_univ)
  · exact ((adV F.toContinuousAffineMap isOpen_univ).comp
      aw1.2).mono H.open_target (fun _ hx => ⟨hx.1, mem_univ _⟩)
  · intro x hx
    change x ∈ K.space ↔ (T (F.symm x)).1.1 = 0
    rw [hKU x (bE5 hx).2, ← eBX _ ((hsource x).mp hx)]
    have hmem (t : Finset V3) :
        F.symm x ∈ F.symm '' convexHull ℝ (t : Set V3) ↔
          x ∈ convexHull ℝ (t : Set V3) := F.symm.injective.mem_set_image
    change x ∈ convexHull ℝ (a : Set V3) ∪ convexHull ℝ (b : Set V3) ↔
      F.symm x ∈ convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v), F.symm w} : Set C3) ∪
        convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v), F.symm z} : Set C3)
    rw [← jU w, ← jU z, hwa, hzb]
    exact (or_congr (hmem a) (hmem b)).symm
  · intro x hx
    change ell x = (T (F.symm x)).2
    rw [iN7 _ ((hsource x).mp hx)]
    simpa only [F.apply_symm_apply] using csZ (F.symm x)
private theorem abo0
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.n9 q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {p : V3} (hp : p ∈ K.space)
    (hpzero : ell p = 0) (hint : q p ∈ interior (q '' K.space))
    (q7 : ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set V3) →
      ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  classical
  obtain ⟨s, hs, hps⟩ := K.aYl hK hp
  have hbound (t : Finset V3) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    simpa [Module.finrank_prod] using hq.cwR hi ht
  have agR := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
  have hne := q7 s hs (intrinsicInterior_subset hps)
  have hs1 : s.card ≠ 1 := by
    intro he
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp he
    have hpv : p = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hps
    obtain ⟨x, hx, hnx⟩ := hne
    apply hnx
    rw [Finset.mem_singleton.mp hx, ← hpv]
    exact hpzero
  by_cases hs2 : s.card = 2
  · exact aboZ K hK hq hi hs hs2 ell hps hpzero hne hint hO hpO
  · exact aboY K hK hbound hs (by have := hbound s hs; omega)
      ell hps hpzero hne hO hpO
theorem abo1
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.n9 q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {p : V3} (hp : p ∈ K.space)
    (hpzero : ell p = 0) (hint : q p ∈ interior (q '' K.space))
    (q7 : ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set V3) →
      ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 := by
  exact abo0 K hK hq hi ell hp hpzero hint q7 hO hpO
theorem q1g
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → V2} (hq : K.n9 q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {p : V3} (hp : p ∈ K.space)
    (hpzero : ell p = 0) (hint : q p ∈ interior (q '' K.space))
    (q7 : ∀ s ∈ K.faces, p ∈ convexHull ℝ (s : Set V3) →
      ∃ v ∈ s, ell v ≠ 0)
    {O : Set V3} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qa V3 C3,
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).1.1 = 0) ∧
      ∀ x ∈ H.source, ell x = (H x).2 :=
  abo1 K hK hq hi ell hp hpzero hint q7 hO hpO
end PoincareMT.aY.dO
namespace Geometry.aaU
open PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
end Geometry.aaU
end
section
open Set Metric Topology
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem bnA.rcx
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j) (hK : Qe K) :
    ∃ H : aac f K ≃ₜ aac g D2,
      ∀ x, (H x : V2) = j ⟨x, x.property.1⟩ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hLK : aac f K ⊆ K := fun _ hx ↦ hx.1
  let J : aac f K → V2 := j ∘ Set.inclusion hLK
  have hJ : IsEmbedding J :=
    (facts.continuous.isClosedEmbedding facts.injective).isEmbedding.comp
      (IsEmbedding.inclusion hLK)
  have hrange : range J = aac g D2 := by
    rw [show aac g D2 = _ from facts.fu7]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨y, hy, heq, hne⟩ := x.property.2
      exact ⟨⟨x, x.property.1⟩, ⟨⟨y, hy⟩, heq, hne⟩, rfl⟩
    · rintro ⟨x, ⟨y, heq, hne⟩, rfl⟩
      exact ⟨⟨x, x.property, y, y.property, heq, hne⟩, rfl⟩
  exact ⟨hJ.toHomeomorph.trans (Homeomorph.setCongr hrange), fun _ ↦ rfl⟩
theorem rcy
    {X : Type*} {f : V2 → X} {K : Set V2} (hKS : K ⊆ D2)
    (p : aac f D2 ≃ₜ aac f D2)
    (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x)
    (hfree : ∀ x, (p x : V2) ≠ x)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2)) :
    ∃ q : aac f K ≃ₜ aac f K,
      Function.Involutive q ∧
      ∀ x : aac f K,
        ∃ hx : (x : V2) ∈ aac f D2, (q x : V2) = p ⟨x, hx⟩ := by
  have hsub : aac f K ⊆ aac f D2 := by
    rintro x ⟨hx, y, hy, hxy, hne⟩
    exact ⟨hKS hx, y, hKS hy, hxy, hne⟩
  let inc := Set.inclusion hsub
  have hmem (x : aac f K) : (p (inc x) : V2) ∈ aac f K := by
    obtain ⟨y, hy, hxy, hne⟩ := x.property.2
    have bx2 := hunique (inc x) y (hKS hy) hxy hne
    exact ⟨bx2 ▸ hy, x, x.property.1, hvalue (inc x), hfree (inc x)⟩
  let q (x : aac f K) : aac f K := ⟨p (inc x), hmem x⟩
  have hinc (x : aac f K) : inc (q x) = p (inc x) := rfl
  have hq : Function.Involutive q := by
    intro x
    apply Subtype.ext
    change (p (inc (q x)) : V2) = x
    rw [hinc, hp]
  have hqc : Qg q :=
    ((p.continuous.comp (continuous_inclusion hsub)).subtype_val).subtype_mk hmem
  let Q : aac f K ≃ₜ aac f K :=
    ⟨⟨q, q, hq, hq⟩, hqc, hqc⟩
  exact ⟨Q, hq, fun x ↦ ⟨hsub x.property, rfl⟩⟩
theorem bnA.abpZ
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j) (hK : Qe K)
    (p : aac f D2 ≃ₜ aac f D2)
    (hp : Function.Involutive p)
    (hvalue : ∀ x, f (p x) = f x)
    (hfree : ∀ x, (p x : V2) ≠ x)
    (lW : ∀ x, (p x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (p x : V2)) :
    ∃ q : aac g D2 ≃ₜ aac g D2,
      Function.Involutive q ∧
      (∀ x, g (q x) = g x) ∧ (∀ x, (q x : V2) ≠ x) ∧
      (∀ x, (q x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2) ∧
      (∀ (x : aac g D2) (y : V2), y ∈ D2 →
        g x = g y → (x : V2) ≠ y → y = (q x : V2)) := by
  obtain ⟨H, hH⟩ := facts.rcx hK
  obtain ⟨r, hr, aDn⟩ := rcy facts.bur p hp hvalue hfree hunique
  let q := H.symm.trans (r.trans H)
  have abR (x : aac f K) : q (H x) = H (r x) := by simp [q]
  have hq2 : Function.Involutive q := by
    intro x
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [abR, abR, hr]
  have aas (x : aac f K) : g (H x) = f x := by
    rw [hH]
    exact facts.keep _
  have bIj : ∀ x, g (q x) = g x := by
    intro x
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [abR, aas, aas]
    obtain ⟨ha, hval⟩ := aDn a
    rw [hval]
    exact hvalue ⟨a, ha⟩
  have gV4 : ∀ x, (q x : V2) ≠ x := by
    intro x h
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [abR] at h
    have hra : r a = a := H.injective (Subtype.ext h)
    obtain ⟨ha, hval⟩ := aDn a
    exact hfree ⟨a, ha⟩ (hval.symm.trans (congrArg Subtype.val hra))
  refine ⟨q, hq2, bIj, gV4, ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := H.surjective x
    rw [abR, hH, hH, facts.boundary, facts.boundary]
    obtain ⟨ha, hval⟩ := aDn a
    rw [hval]
    exact lW ⟨a, ha⟩
  · intro x y hy hxy hne
    have hold : ∀ a ∈ D2, ∀ b ∈ D2, ∀ d ∈ D2,
        f a = f b → f a = f d → a ≠ b → a ≠ d → b = d := by
      intro a ha b hb d hd hab had hnab e2u
      let aG : aac f D2 := ⟨a, ha, b, hb, hab, hnab⟩
      exact (hunique aG b hb hab hnab).trans (hunique aG d hd had e2u).symm
    exact facts.mRv hold x x.property.1 y hy (q x) (q x).property.1
      hxy (bIj x).symm hne (Ne.symm (gV4 x))
end PoincareMT.aY.dO.aef
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem bnA.rct
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j)
    (ae4 : aac f D2 → aac f D2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2) (hxy : g x = g y) (hne : x ≠ y) :
    D2 ∩ f ⁻¹' {g x} ⊆ K := by
  have hrel : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hne⟩
  rw [facts.fva] at hrel
  obtain ⟨⟨a, b⟩, ⟨hab, dN4⟩, eDQ⟩ := hrel
  have hja : j a = x := congrArg Prod.fst eDQ
  have hfa : f a = g x := (facts.keep a).symm.trans (congrArg g hja)
  let aG : aac f D2 := ⟨a, facts.bur a.property, b,
    facts.bur b.property, hab, dN4⟩
  intro z hz
  have hfz : f z = g x := hz.2
  by_cases hza : z = (a : V2)
  · exact hza ▸ a.property
  · have hzb : z = (b : V2) :=
      (hunique aG z hz.1 (hfa.trans hfz.symm) (Ne.symm hza)).trans
        (hunique aG b (facts.bur b.property) hab dN4).symm
    exact hzb ▸ b.property
theorem bnA.rcv
    {X : Type*} {f g : V2 → X} {K B : Set V2} {T : Set X} {j : K → V2}
    (facts : bnA f g K j)
    (hbad : aac f D2 ∩ f ⁻¹' T ⊆ B) (hKB : Disjoint K B)
    {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2) (hxy : g x = g y) (hne : x ≠ y) :
    g x ∉ T := by
  intro hxT
  have hrel : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, hne⟩
  rw [facts.fva] at hrel
  obtain ⟨⟨a, b⟩, ⟨hab, dN4⟩, eDQ⟩ := hrel
  have hja : j a = x := congrArg Prod.fst eDQ
  have haG : (a : V2) ∈ aac f D2 :=
    ⟨facts.bur a.property, b, facts.bur b.property, hab, dN4⟩
  have haT : f a ∈ T := by
    rw [← facts.keep a, hja]
    exact hxT
  exact disjoint_left.mp hKB a.property (hbad ⟨haG, haT⟩)
theorem bnA.rcw
    {X : Type*} {f g : V2 → X} {K B : Set V2} {T W : Set X} {j : K → V2}
    (facts : bnA f g K j)
    (hcover : D2 ⊆ K ∪ B) (himage : g '' D2 ⊆ f '' D2 ∪ T)
    (hW : Disjoint W (f '' B ∪ T)) :
    g '' D2 ∩ W = f '' D2 ∩ W := by
  ext z
  constructor
  · rintro ⟨hz, hzW⟩
    rcases himage hz with hz | hz
    · exact ⟨hz, hzW⟩
    · exact False.elim (disjoint_left.mp hW hzW (Or.inr hz))
  · rintro ⟨⟨x, hx, rfl⟩, hxW⟩
    rcases hcover hx with hxK | hxB
    · exact ⟨⟨j ⟨x, hxK⟩, facts.mapsTo _, facts.keep _⟩, hxW⟩
    · exact False.elim (disjoint_left.mp hW hxW (Or.inl ⟨x, hxB, rfl⟩))
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
structure anM {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (f : V2 → X) (R : Set X) where
  Index : Type
  finiteIndex : Finite Index
  pieces : Index → Set V2
  mate : Index → Index
  eDs : Function.Involutive mate
  cover : ⋃ i, pieces i = aac f D2
  compact : ∀ i, Qe (pieces i)
  connected : ∀ i, IsConnected (pieces i)
  disjoint : Pairwise (fun i k ↦ Disjoint (pieces i) (pieces k))
  models : ∀ i, fwy (pieces i)
  ae4 : aac f D2 ≃ₜ aac f D2
  dI9 : ae4.f8
  gVD : Function.Involutive ae4
  cMq : ∀ x, f (ae4 x) = f x
  dg7 : ∀ x, (ae4 x : V2) ≠ x
  gaW : ∀ x, (ae4 x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2
  dub : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
    f x = f y → (x : V2) ≠ y → y = (ae4 x : V2)
  bU3 : ∀ (i : Index) (x : aac f D2),
    (x : V2) ∈ pieces i → (ae4 x : V2) ∈ pieces (mate i)
  crossings : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y → f x = f y →
    Nonempty (aU6 e f R x y)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace dKA
theorem rIa
    {E F X Y ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {Q : ι → OpenPartialHomeomorph E X} {R : κ → OpenPartialHomeomorph F Y}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hQc : ∀ x, ∃ i, x ∈ (Q i).target) (hRc : ∀ y, ∃ j, y ∈ (R j).target)
    (p : ℝ) [Fact (0 < p)] (hp : 4 < p)
    {delta : ℝ} (hd : 0 < delta) (hd1 : delta < 1)
    (f : X × ℝ → Y × ℝ) (g : X → Y) (U : Set X) (hU : IsOpen U)
    (hf : IsLocalHomeomorphOn f (univ ×ˢ Ioo (-1) 1))
    (aNM : MapsTo f (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1))
    (hg : IsLocalHomeomorphOn g U)
    (hprod : EqOn f (fun z => (g z.1, z.2)) (U ×ˢ Ioo (-1) 1))
    (asx : aCq (aAJ Q (aNo ℝ)) (aAJ R (aNo ℝ))
      f (univ ×ˢ Ioo (-1) 1)) (abw : aCq Q R g U)
    (K : Set (X × AddCircle p)) (w : X × AddCircle p → ℝ)
    (hc : Continuous w) (hw : ∀ z, w z ∈ Icc 0 1)
    (hout : ∀ z, z ∉ (U ×ˢ univ) ∪
      (univ ×ˢ (((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta)) → w z = 0)
    (lP : ∀ z ∈ K, w z = 1)
    (blT : ∀ i, k7
      (w ∘ aAJ Q (AddCircle.bBB p) i)
      (aAJ Q (AddCircle.bBB p) i).source) :
    let W := (U ×ˢ univ) ∪
      (univ ×ˢ (((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta))
    let A := aAJ Q (AddCircle.bBB p)
    let B := aAJ R (AddCircle.bBB p)
    ∃ (F : (X × AddCircle p) × ℝ → (Y × AddCircle p) × ℝ)
      (G : X × AddCircle p → Y × AddCircle p),
      IsLocalHomeomorphOn F (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo F (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      aCq (aAJ A (aNo ℝ)) (aAJ B (aNo ℝ))
        F (univ ×ˢ Ioo (-1) 1) ∧
      IsLocalHomeomorphOn G W ∧ aCq A B G W ∧
      EqOn F (fun z => (G z.1, z.2)) (K ×ˢ Ioo (-1) 1) ∧
      EqOn G (fun z => (g z.1, z.2)) (U ×ˢ univ) ∧
      (∀ x : X, ∀ s ∈ Ioo (-delta) delta,
        G (x, (s : AddCircle p)) = ((f (x, s)).1, ((f (x, s)).2 : AddCircle p))) ∧
      (∀ z ∈ univ ×ˢ Ioo (-1) 1,
        ∃ t ∈ Ioo (-1) 1, (F z).1.1 = (f (z.1.1, t)).1) ∧
      ∀ z ∈ W, ∃ t ∈ Ioo (-1) 1, (G z).1 = (f (z.1, t)).1 := by
  have hdp : delta < p / 2 := by linarith
  have ju : ∀ z ∈ univ ×ˢ Ioo (-1) 1, |(f z).2| < 1 :=
    fun _ hz => abs_lt.mpr (aNM hz).2
  obtain ⟨a, hda, ha1, ha⟩ := acZd
    (fun z => (f z).2) hf.continuousOn.snd ju hd hd1
  obtain ⟨L, alH, hinv, _, hL, hLi, ccQ⟩ :=
    AddCircle.acZe p hp
      (r := a) (R := (a + 1) / 2) (hd.trans hda) (by linarith) (by linarith)
  have ha' : ∀ x : X, ∀ s : ℝ, |s| ≤ delta → |(f (x, s)).2| ≤ a :=
    fun x s hs => (ha (x, s) ⟨mem_univ _, abs_le.mp hs⟩).le
  obtain ⟨G, hG, hGo, hGn, acZf, kuG⟩ :=
    acZg p hd hd1.le hdp hda.le L hL alH hinv f g U hU hf hg hprod ha'
  have anu := acZh hQ hR hQc hRc p hd1.le hdp
    f g U asx abw G hGo hGn
  obtain ⟨hh, acZi, acZj⟩ := acZk L hL hLi f hf aNM
  obtain ⟨acZl, acZm⟩ := AddCircle.acZn p L ccQ
  have dZO := acZo hQ hR (AddCircle.gfk p)
    hQc hRc (AddCircle.fzd p) L hL acZl acZm f asx
  let W := (U ×ˢ univ) ∪
    (univ ×ˢ (((↑) : ℝ → AddCircle p) '' Ioo (-delta) delta))
  let A := aAJ Q (AddCircle.bBB p)
  let B := aAJ R (AddCircle.bBB p)
  have nj8 : aCq A A id univ :=
    (hQ.prodMap (AddCircle.gfk p)).mono isOpen_univ
      (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have aG1 : univ ×ˢ Ioo (-delta) delta ⊆
      (univ : Set (X × AddCircle p)) ×ˢ Ioo (-1) 1 := by
    intro z hz
    exact ⟨mem_univ _, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  obtain ⟨F, hF, bhU, fxF, akw, acZp⟩ :=
    aPj.acZq A B nj8
      (cjE Q (AddCircle.bBB p) hQc (AddCircle.fzd p))
      W K anu.isOpen delta hd hd1.le (conjugation L f) G
      (hh.mono aG1) hG (fun _ hz => acZi (aG1 hz)) acZf
      (dZO.mono (isOpen_univ.prod isOpen_Ioo) aG1) anu
      w hc hw hout lP blT
  refine ⟨F, G, hF, bhU, akw, hG, anu, fxF, hGo, hGn, ?_, kuG⟩
  intro z hz
  rcases acZp z hz with ⟨t, ht, he⟩ | ⟨hxW, he⟩
  · obtain ⟨s, hs, hsp⟩ := acZj (z.1, t) (aG1 ⟨mem_univ _, ht⟩)
    exact ⟨s, hs, (congrArg Prod.fst he).trans hsp⟩
  · obtain ⟨s, hs, hsp⟩ := kuG z.1 hxW
    exact ⟨s, hs, (congrArg Prod.fst he).trans hsp⟩
end dKA
end
section
open Set Metric Geometry
private theorem aaLK
    {X : Type*} [Qb X] {A O U W : Set X}
    (hAO : A ⊆ O) (hOU : O ⊆ U)
    (hA : IsOpen ((Subtype.val : U → X) ⁻¹' A))
    (hO : IsOpen ((Subtype.val : W → X) ⁻¹' O)) :
    IsOpen ((Subtype.val : W → X) ⁻¹' A) := by
  obtain ⟨V, hV, hVA⟩ := isOpen_induced_iff.mp hA
  have heq : A = V ∩ O := by
    ext x
    constructor
    · intro hx
      have hxu := hOU (hAO hx)
      have hh := congrArg (fun T : Set U => (⟨x, hxu⟩ : U) ∈ T) hVA
      exact ⟨(show x ∈ V ↔ x ∈ A from eq_iff_iff.mp hh).mpr hx, hAO hx⟩
    · intro hx
      have hh := congrArg (fun T : Set U => (⟨x, hOU hx.2⟩ : U) ∈ T) hVA
      exact (show x ∈ V ↔ x ∈ A from eq_iff_iff.mp hh).mp hx.1
  rw [heq, preimage_inter]
  exact (hV.preimage continuous_subtype_val).inter hO
namespace Set.c8
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aaLL
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {D B : Set E} (hD : c8 V3 D B) {p : E} (hp : p ∈ B) :
    ∃ d q : Set E, c8 V2 d q ∧ d ⊆ B ∧
      p ∈ d \ q ∧ IsOpen ((Subtype.val : B → E) ⁻¹' (d \ q)) := by
  obtain ⟨H, hH, hHB⟩ := hD.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_, L, _, _, hL, hLs⟩ := hD.aN8
  let HB := H.aqz hD.1 isClosed_closedBall.frontier_subset hHB
  have hB : HB.f8 :=
    hH.aqz hD.1 isClosed_closedBall.frontier_subset hHB L hL hLs
  exact hB.iMW (isCompact_closedBall _ _)
    (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    (by simp) ⟨p, hp⟩
theorem aaLM
    {E : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {D B U W : Set E} (hD : c8 V3 D B)
    (H : (B ×ˢ J : Set (E × ℝ)) ≃ₜ U) (hH : H.f8) (hUW : U ⊆ W)
    (hbase : ∀ x (hx : x ∈ B),
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x)
    (σ : E × ℝ → E) (aBp : ∀ z, (H z : E) = σ z)
    {η : ℝ} (hη : 0 < η) (eKr : η ≤ 1)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ η →
      IsOpen ((Subtype.val : W → E) ⁻¹' (σ '' (B ×ˢ Ioo (-ε) ε))))
    {p : E} (hp : p ∈ B) :
    ∃ d q : Set E, c8 (V2 × ℝ) d q ∧ d ⊆ W ∧
      p ∈ d \ q ∧ IsOpen ((Subtype.val : W → E) ⁻¹' (d \ q)) := by
  obtain ⟨b, r, hb, hbB, hpb, kFA⟩ := hD.aaLL hp
  have hσ : fF σ (B ×ˢ J) := by
    obtain ⟨f, hf, aeh⟩ := hH
    exact hf.congr (fun z hz => (aeh ⟨z, hz⟩).symm.trans (aBp ⟨z, hz⟩))
  have qUL : InjOn σ (B ×ˢ J) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aBp ⟨x, hx⟩).trans (hxy.trans (aBp ⟨y, hy⟩).symm))))
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  have hεη : ε ≤ η := by dsimp [ε]; linarith
  have a1J : ε ≤ 1 := hεη.trans eKr
  let A := b ×ˢ Icc (-ε) ε
  let R := (r ×ˢ Icc (-ε) ε) ∪ (b ×ˢ ({-ε, ε} : Set ℝ))
  have hA : c8 (V2 × ℝ) A R :=
    hb.prod (aa2 (by linarith : -ε < ε))
  have hAB : A ⊆ B ×ˢ J := fun z hz =>
    ⟨hbB hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hσU : MapsTo σ (B ×ˢ J) U :=
    fun z hz => (aBp ⟨z, hz⟩) ▸ (H ⟨z, hz⟩).property
  have hinner : A \ R = (b \ r) ×ˢ Ioo (-ε) ε := by
    ext z
    change (z.1 ∈ b ∧ -ε ≤ z.2 ∧ z.2 ≤ ε) ∧
        ¬((z.1 ∈ r ∧ -ε ≤ z.2 ∧ z.2 ≤ ε) ∨
          (z.1 ∈ b ∧ (z.2 = -ε ∨ z.2 = ε))) ↔
      (z.1 ∈ b ∧ z.1 ∉ r) ∧ -ε < z.2 ∧ z.2 < ε
    constructor
    · rintro ⟨⟨hzb, hl, hu⟩, hn⟩
      refine ⟨⟨hzb, fun hr => hn (Or.inl ⟨hr, hl, hu⟩)⟩, ?_, ?_⟩
      · exact lt_of_le_of_ne hl (fun ht => hn (Or.inr ⟨hzb, Or.inl ht.symm⟩))
      · exact lt_of_le_of_ne hu (fun ht => hn (Or.inr ⟨hzb, Or.inr ht⟩))
    · rintro ⟨⟨hzb, hzr⟩, hl, hu⟩
      refine ⟨⟨hzb, hl.le, hu.le⟩, ?_⟩
      rintro (⟨hr, _⟩ | ⟨_, ht | ht⟩)
      · exact hzr hr
      · linarith
      · linarith
  have himage : σ '' A \ σ '' R = σ '' ((b \ r) ×ˢ Ioo (-ε) ε) := by
    rw [← hinner]
    simpa only [inter_eq_right.mpr hA.1] using
      (Set.InjOn.image_sdiff (t := R) (qUL.mono hAB)).symm
  have hrel : IsOpen ((Subtype.val : U → E) ⁻¹' (σ '' A \ σ '' R)) := by
    let V : Set (B ×ˢ J : Set (E × ℝ)) :=
      (fun z => (⟨(z : E × ℝ).1, z.property.1⟩ : B)) ⁻¹'
        ((Subtype.val : B → E) ⁻¹' (b \ r)) ∩
      (fun z => (z : E × ℝ).2) ⁻¹' Ioo (-ε) ε
    have hV : IsOpen V :=
      (kFA.preimage ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).inter
        (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val))
    have heq : H '' V = (Subtype.val : U → E) ⁻¹' (σ '' A \ σ '' R) := by
      rw [himage]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨hz.1, hz.2⟩, (aBp z).symm⟩
      · rintro ⟨z, hz, hzy⟩
        have hzB : z ∈ B ×ˢ J :=
          ⟨hbB hz.1.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
        exact ⟨⟨z, hzB⟩, ⟨hz.1, hz.2⟩, Subtype.ext ((aBp _).trans hzy)⟩
    rw [← heq]
    exact H.isOpenMap V hV
  refine ⟨σ '' A, σ '' R, hA.aqT hσ hAB qUL,
    (image_subset_iff.mpr (fun z hz => hUW (hσU (hAB hz)))), ?_, ?_⟩
  · rw [himage]
    exact ⟨(p, 0), ⟨hpb, by constructor <;> linarith⟩,
      (aBp ⟨(p, 0), hp, by norm_num, zero_le_one⟩).symm.trans (hbase p hp)⟩
  · apply aaLK (U := U)
      (O := σ '' (B ×ˢ Ioo (-ε) ε)) ?_ ?_ hrel (hopen ε hε hεη)
    · rw [himage]
      exact image_mono (prod_mono (sdiff_subset.trans hbB) subset_rfl)
    · rintro _ ⟨z, hz, rfl⟩
      exact hσU ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
end Set.c8
end
section
open Set Metric
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem aaqr
    {X A : Type*} [Qb X] [T2Space X]
    [Qb A] [CompactSpace A]
    {K S O : Set X} (C : (A × I) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K) (hSO : S ⊆ O)
    (hzero : ∀ z, (C z : X) ∈ S ↔ (z.2 : ℝ) = 0)
    (j : P2 → X) (hj : Qh j Disk)
    (kZ : ∀ z ∈ Disk, j z ∈ S ↔ z ∈ Rim) :
    ∃ (a δ : ℝ) (positive : Bool),
      0 < a ∧ a < 1 ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      MapsTo j {z : P2 | ‖z‖ ∈ Icc a 1} O ∧
      (∀ z : P2, ‖z‖ ∈ Ico a 1 → ∀ w : A × I, (C w : X) = j z →
        if positive then 0 < (w.2 : ℝ) else (w.2 : ℝ) < 0) ∧
      ∀ w : A × I,
        (if positive then (w.2 : ℝ) ∈ Ico (-δ) 0 else (w.2 : ℝ) ∈ Ioc 0 δ) →
        (C w : X) ∉ j '' Disk := by
  classical
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let bad : Set Disk := (fun z : Disk => j z) ⁻¹' Oᶜ
  have hbad : Qe bad := (hO.isClosed_compl.preimage hj.domRestrict).isCompact
  have hlt (z : Disk) (hz : z ∈ bad) : ‖(z : P2)‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property)
    intro heq
    exact hz (hSO ((kZ z z.property).mpr (mem_sphere_zero_iff_norm.mpr heq)))
  have hex : ∃ r : ℝ, r < 1 ∧ ∀ z ∈ bad, ‖(z : P2)‖ ≤ r :=
    hbad.exists_forall_le' (α := OrderDual ℝ)
      (continuous_norm.comp continuous_subtype_val).continuousOn hlt
  obtain ⟨r, hr, f5T⟩ := hex
  obtain ⟨a, hra, ha1⟩ := exists_between (max_lt hr zero_lt_one)
  have ha : 0 < a := (le_max_right r 0).trans_lt hra
  have hmaps : MapsTo j {z : P2 | ‖z‖ ∈ Icc a 1} O := by
    intro z hz
    by_contra hnot
    have hbound := f5T ⟨z,mem_closedBall_zero_iff.mpr hz.2⟩ hnot
    have mEi : r < a := (le_max_left r 0).trans_lt hra
    exact (not_lt_of_ge (hz.1.trans hbound)) mEi
  let shell := {z : P2 | ‖z‖ ∈ Ico a 1}
  have cax := mD8 ha ha1
  let : PreconnectedSpace shell := isPreconnected_iff_preconnectedSpace.mp cax.isPreconnected
  let lift : shell → K := fun z =>
    ⟨j z,hOK (hmaps ⟨z.property.1,z.property.2.le⟩)⟩
  have hlift : Qg lift := by
    apply Continuous.subtype_mk
    exact hj.comp_continuous continuous_subtype_val
      (fun z => mem_closedBall_zero_iff.mpr z.property.2.le)
  let height : shell → ℝ := fun z => (C.symm (lift z)).2
  have ju : Qg height :=
    continuous_subtype_val.comp (continuous_snd.comp (C.symm.continuous.comp hlift))
  have hnonzero (z : shell) : height z ≠ 0 := by
    intro hz
    have hm := (hzero (C.symm (lift z))).mpr hz
    rw [C.apply_symm_apply] at hm
    have lW := (kZ z (mem_closedBall_zero_iff.mpr z.property.2.le)).mp hm
    exact (ne_of_lt z.property.2) (mem_sphere_zero_iff_norm.mp lW)
  have hsign := isPreconnected_univ.mapsTo_Ioi_or_Iio ju.continuousOn
    (fun z _ => hnonzero z)
  obtain ⟨positive, hsign⟩ : ∃ positive : Bool, ∀ z : shell,
      if positive then 0 < height z else height z < 0 := by
    rcases hsign with hpos | hneg
    · exact ⟨true,fun z => hpos (mem_univ z)⟩
    · exact ⟨false,fun z => hneg (mem_univ z)⟩
  have iMB (z : P2) (hz : ‖z‖ ∈ Ico a 1) (w : A × I)
      (hw : (C w : X) = j z) :
      if positive then 0 < (w.2 : ℝ) else (w.2 : ℝ) < 0 := by
    have heq : C w = lift ⟨z,hz⟩ := Subtype.ext hw
    have hh : C.symm (lift ⟨z,hz⟩) = w := by rw [←heq,C.symm_apply_apply]
    simpa only [height,hh] using hsign ⟨z,hz⟩
  let core := j '' closedBall (0 : P2) a
  have lP : Qe core := (isCompact_closedBall _ _).image_of_continuousOn
    (hj.mono (closedBall_subset_closedBall ha1.le))
  have iMC (x : A) : (C (x,⟨0,by norm_num⟩) : X) ∈ coreᶜ := by
    rintro ⟨z,hz,heq⟩
    have hzD := closedBall_subset_closedBall ha1.le hz
    have hzS : j z ∈ S := heq ▸ (hzero (x,⟨0,by norm_num⟩)).mpr rfl
    have hz1 := mem_sphere_zero_iff_norm.mp ((kZ z hzD).mp hzS)
    have hza := mem_closedBall_zero_iff.mp hz
    linarith
  obtain ⟨δ,hδ,aqE,aG1⟩ :=
    (continuous_subtype_val.comp C.continuous).ciJ
      lP.isClosed.isOpen_compl iMC
  refine ⟨a,δ,positive,ha,ha1,hδ,aqE,hmaps,iMB,?_⟩
  intro w hw mD9
  obtain ⟨z,hz,heq⟩ := mD9
  have htime : |(w.2 : ℝ)| ≤ δ := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw ⊢ <;>
      exact abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
  have iMD := aG1 w.1 w.2 htime
  have haz : a < ‖z‖ := by
    by_contra h
    exact iMD ⟨z,mem_closedBall_zero_iff.mpr (le_of_not_gt h),heq⟩
  have bvo : (w.2 : ℝ) ≠ 0 := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw ⊢ <;> linarith [hw.1,hw.2]
  have b93 : ‖z‖ < 1 := by
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz)
    intro hz1
    have hzS := (kZ z hz).mpr (mem_sphere_zero_iff_norm.mpr hz1)
    exact bvo ((hzero w).mp (heq ▸ hzS))
  have hs := iMB z ⟨haz.le,b93⟩ w heq.symm
  cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hw hs <;> linarith [hw.1,hw.2]
end PoincareMT.aY
end
section
open Set CategoryTheory Limits
open scoped BigOperators
universe u v
namespace PoincareMT.aY
theorem j3.aazz
    {X V : Type u} {ι : Type v} [Qb X] [T2Space X] [Fintype V]
    {e : ι → Qa X (Fin 3 → ℝ)}
    (D : V → Set X) (hD : ∀ v, Qe (D v))
    (hPL : ∀ v, j3 e (D v)) (n : ℕ) :
    Fintype.card V ≤ {v | IsZero (a3x.homology (D v) n)}.ncard +
      ∑ v, Module.finrank (ZMod 2) (a3x.homology (D v) n) := by
  classical
  let : ∀ v, Module.Finite (ZMod 2) (a3x.homology (D v) n) :=
    fun v => (hPL v).iN9 (hD v) n
  have hpoint (v : V) : 1 ≤
      (if IsZero (a3x.homology (D v) n) then 1 else 0) +
        Module.finrank (ZMod 2) (a3x.homology (D v) n) := by
    split_ifs with hz
    · omega
    · have hpos : 0 < Module.finrank (ZMod 2)
          (a3x.homology (D v) n) := by
        apply Nat.pos_of_ne_zero
        intro hzero
        exact hz (ModuleCat.isZero_iff_subsingleton.mpr
          (Module.finrank_zero_iff.mp hzero))
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  simpa [Finset.sum_add_distrib, Set.ncard_eq_toFinset_card'] using hsum
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.qLY
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R P U : Set X}
    (he : j3 e R) (hR : Qe R) (hP : Qe P)
    (hRP : R ⊆ interior P) (hU : IsOpen U) (hUR : closure U ⊆ interior R)
    (j8 : j3 e (P \ U)) :
    j3 e (R \ U) ∧ Qe (R \ U) ∧
      R \ U = R ∩ (P \ U) ∧
      frontier (R \ U) = frontier R ∪ frontier U ∧
      frontier (P \ U) = frontier P ∪ frontier U ∧
      Disjoint (R \ U) (frontier P) ∧ frontier R ⊆ R \ U ∧
      frontier U ⊆ interior R ∧
      (P \ U) \ (R \ U) = P \ R := by
  have hUP : closure U ⊆ interior P := hUR.trans interior_subset |>.trans hRP
  obtain ⟨hQc, _, hQf, _, _, _⟩ :=
    eBq hR hU hUR
  obtain ⟨_, _, hPf, _, _, _⟩ := eBq hP hU hUP
  have hEq : R \ U = R ∩ (P \ U) := by
    ext x
    constructor
    · exact fun h => ⟨h.1, interior_subset (hRP h.1), h.2⟩
    · exact fun h => ⟨h.1, h.2.2⟩
  have iMc : Disjoint (frontier R) (frontier (P \ U)) := by
    rw [hPf]
    apply disjoint_left.mpr
    intro x hx hy
    rcases hy with hy | hy
    · exact hy.2 (hRP (hR.isClosed.frontier_subset hx))
    · exact hx.2 (hUR (frontier_subset_closure hy))
  refine ⟨hEq.symm ▸ he.mDq j8 iMc,
    hQc, hEq, hQf, hPf, ?_, ?_, frontier_subset_closure.trans hUR, ?_⟩
  · exact disjoint_left.mpr (fun _ hx hy => hy.2 (hRP hx.1))
  · exact fun x hx => ⟨hR.isClosed.frontier_subset hx,
      fun hxU => hx.2 (hUR (subset_closure hxU))⟩
  · ext x
    constructor
    · intro hx
      exact ⟨hx.1.1, fun hxR => hx.2 ⟨hxR, hx.1.2⟩⟩
    · intro hx
      have hxU : x ∉ U := fun hxU => hx.2 (interior_subset (hUR (subset_closure hxU)))
      exact ⟨⟨hx.1, hxU⟩, fun hxR => hx.2 hxR.1⟩
end PoincareMT.aY
end
section
open Set Geometry aDv
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Axis" => (Prod.snd : P2 → ℝ) ⁻¹' ({0} : Set ℝ)
theorem aaoQ
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {K N : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hNK : N ≤ K)
    (g : E → X) (hgc : ContinuousOn g K.space) (hgi : InjOn g K.space)
    {Z : Set X} (hZ : IsClosed Z)
    (hmark : ∀ x ∈ K.space, g x ∈ Z ↔ x ∈ N.space)
    {s a : Finset E} (hs : s ∈ K.faces) (ha : a ∈ K.faces)
    (hs3 : s.card = 3) (ha2 : a.card = 2) (has : a ⊆ s)
    {u : E} (hu : u ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
    (huZ : g u ∉ Z)
    (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (F : P2 →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] P2)
    (hRF : Function.LeftInverse R F)
    (hFR : EqOn (F ∘ R) id (affineSpan ℝ (A '' (s : Set E))))
    (n8 : F '' convexHull ℝ (range atV) = convexHull ℝ (A '' (s : Set E)))
    (hbase : F '' segment ℝ (0, 0) (1, 0) = convexHull ℝ (A '' (a : Set E)))
    {W : Set P2} {p q c d : P2}
    (hW : c8 ℝ W {p, q}) (hpq : p.1 < q.1)
    (hp : p.2 = 0) (hq : q.2 = 0)
    (hup : ∀ z ∈ W, 0 ≤ z.2) (df6 : W ∩ Axis = {p, q})
    (hFW : F '' W ⊆ A '' (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∪
      intrinsicInterior ℝ (convexHull ℝ (a : Set E))))
    (G : SimplicialComplex ℝ V3) {Sigma : Set X}
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)))
    (aar : Q.symm '' G.space = Sigma ∩ (g '' convexHull ℝ (s : Set E)))
    (kO : Disjoint W (R '' G.space))
    (kS : (R '' G.space) ∩ segment ℝ p q = {c, d}) (hcd : c ≠ d)
    (hfinite : ((g '' convexHull ℝ (a : Set E)) ∩ Sigma).Finite) :
    let j : P2 → X := fun z => Q.symm (F z)
    let edge := g '' convexHull ℝ (a : Set E)
    ∃ (H : X ≃ₜ X) (C U : Set X),
      IsOpen U ∧ IsCompact C ∧ C ⊆ U ∧
      Disjoint U Z ∧ Disjoint U (g '' K.vertices) ∧
      (∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
        Disjoint U (g '' convexHull ℝ (t : Set E))) ∧
      (∀ y ∉ C, H y = y) ∧ (∀ y ∉ U, H y = y) ∧
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id (edge \ j '' segment ℝ p q) ∧
      H '' edge = (edge \ j '' segment ℝ p q) ∪ j '' W ∧
      edge ∩ (H.symm '' Sigma) = (edge ∩ Sigma) \ {j c, j d} ∧
      (edge ∩ (H.symm '' Sigma)).ncard = (edge ∩ Sigma).ncard - 2 ∧
      EqOn H id Z ∧ EqOn H id (g '' K.vertices) ∧
      (∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
        (g '' convexHull ℝ (t : Set E)) ∩ (H.symm '' Sigma) =
          (g '' convexHull ℝ (t : Set E)) ∩ Sigma) ∧
      (∀ t ∈ K.faces, t.card ≤ 2 → t ≠ a →
        ((g '' convexHull ℝ (t : Set E)) ∩ (H.symm '' Sigma)).ncard =
          ((g '' convexHull ℝ (t : Set E)) ∩ Sigma).ncard) ∧
      edge ∩ C ⊆ j '' segment ℝ p q ∧
      Disjoint C (edge ∩ (H.symm '' Sigma)) := by
  classical
  let j : P2 → X := fun z => Q.symm (F z)
  let edge := g '' convexHull ℝ (a : Set E)
  let L := intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∪
    intrinsicInterior ℝ (convexHull ℝ (a : Set E))
  have hLa : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (s : Set E) := convexHull_mono has
  have hLs : L ⊆ convexHull ℝ (s : Set E) := by
    rintro x (hx | hx)
    · exact intrinsicInterior_subset hx
    · exact hLa (intrinsicInterior_subset hx)
  have aaoR : Convex ℝ L :=
    (convex_convexHull ℝ (s : Set E)).aaoS
      (convex_convexHull ℝ (a : Set E)) hLa
  have hAi : A '' convexHull ℝ (s : Set E) = convexHull ℝ (A '' (s : Set E)) :=
    A.toAffineMap.image_convexHull _
  have qMK : A '' convexHull ℝ (a : Set E) = convexHull ℝ (A '' (a : Set E)) :=
    A.toAffineMap.image_convexHull _
  have htarget {y : V3} (hy : y ∈ convexHull ℝ (A '' (s : Set E))) : y ∈ Q.target := by
    obtain ⟨x, hx, rfl⟩ := hAi.symm.subset hy
    rw [← hA hx]
    exact Q.mapsTo (hmap hx)
  have yQ {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : Q.symm (A x) = g x := by
    rw [← hA hx]
    exact Q.left_inv (hmap hx)
  have aaoT {z : P2} (hz : F z ∈ convexHull ℝ (A '' (s : Set E))) :
      j z ∈ g '' convexHull ℝ (s : Set E) := by
    obtain ⟨x, hx, heq⟩ := hAi.symm.subset hz
    exact ⟨x, hx, (yQ hx).symm.trans (congrArg Q.symm heq)⟩
  have mDS {z : P2} (hz : F z ∈ convexHull ℝ (A '' (s : Set E))) :
      j z ∈ Sigma ↔ z ∈ R '' G.space := by
    constructor
    · intro hzS
      obtain ⟨y, hy, heq⟩ := aar.symm.subset ⟨hzS, aaoT hz⟩
      have hyz : y = F z := Q.symm.injOn (htarget (hGT hy)) (htarget hz) heq
      exact ⟨y, hy, hyz ▸ hRF z⟩
    · rintro ⟨y, hy, rfl⟩
      have heq : F (R y) = y := hFR (convexHull_subset_affineSpan _ (hGT hy))
      exact (aar.subset ⟨y, hy, (congrArg Q.symm heq).symm⟩).1
  obtain ⟨U, hU, hLU, hUZ, hUV, dHc⟩ :=
    Geometry.SimplicialComplex.aaoU
      hK hNK g hgc hgi hZ hmark hs ha hs3 ha2 has hu huZ
  have hpq' : p ≠ q := fun h => hpq.ne (congrArg Prod.fst h)
  obtain ⟨n, P, _, _, _, _, hB, _, _, kcc⟩ :=
    mDT hW hpq' hup df6
  have hBL : MapsTo F (closure P.inside) (A '' L) :=
    kcc (F ⁻¹' (A '' L))
      ((aaoR.affine_image A.toAffineMap).affine_preimage F.toAffineMap)
      (fun z hz => hFW ⟨z, hz, rfl⟩)
  obtain ⟨T, aGz, fFr, _⟩ := F.qML hRF.injective (by simp)
  have hzero : ∀ z ∈ closure P.inside,
      T (z, 0) ∈ Q.target ∧ Q.symm (T (z, 0)) ∈ U := by
    intro z hz
    obtain ⟨x, hx, heq⟩ := hBL hz
    rw [aGz, ← heq]
    exact ⟨htarget (hAi.subset ⟨x, hLs hx, rfl⟩),
      (yQ (hLs hx)).symm ▸ hLU ⟨x, hx, rfl⟩⟩
  have hwB : segment ℝ p q ⊆ closure P.inside := subset_union_right.trans hB.1
  have hWB : W ⊆ closure P.inside := subset_union_left.trans hB.1
  have gQX {z : P2} (hz : z ∈ closure P.inside) :
      F z ∈ convexHull ℝ (A '' (s : Set E)) :=
    hAi.subset ((image_mono hLs) (hBL hz))
  have eZc : InjOn j (closure P.inside) := by
    intro x hx y hy hxy
    exact hRF.injective (Q.symm.injOn (htarget (gQX hx)) (htarget (gQX hy)) hxy)
  have hc : c ∈ segment ℝ p q := (kS.symm.subset (by simp)).2
  have hd : d ∈ segment ℝ p q := (kS.symm.subset (by simp)).2
  have hjcd : j c ≠ j d := fun h => hcd (eZc (hwB hc) (hwB hd) h)
  have bqC : Disjoint W ((fun z : P2 => Q.symm (T (z, 0))) ⁻¹' Sigma) := by
    apply disjoint_left.mpr
    intro z hz hzs
    apply disjoint_left.mp kO hz
    apply (mDS (gQX (hWB hz))).mp
    change Q.symm (T (z, 0)) ∈ Sigma at hzs
    simpa only [aGz] using hzs
  have bcj : ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ p q) ∩ Sigma =
      {j c, j d} := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzS⟩
      have hzG : z ∈ R '' G.space := (mDS (gQX (hwB hz))).mp
        (by simpa only [aGz] using hzS)
      have iMp := kS.subset ⟨hzG, hz⟩
      rcases iMp with iMp | iMp
      · exact Or.inl (by simpa only [aGz] using congrArg j iMp)
      · exact Or.inr (by simpa only [aGz, mem_singleton_iff] using congrArg j iMp)
    · intro hx
      have j6 {z : P2} (hz : z ∈ ({c, d} : Set P2)) :
          j z ∈ ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ p q) ∩ Sigma := by
        have hzc := kS.symm.subset hz
        exact ⟨⟨z, hzc.2, by simp only [aGz]; rfl⟩,
          (mDS (gQX (hwB hzc.2))).mpr hzc.1⟩
      rcases hx with hx | hx
      · exact hx ▸ j6 (by simp)
      · exact hx ▸ j6 (by simp)
  have cLD : segment ℝ p q ⊆ segment ℝ (0, 0) (1, 0) := by
    have j6 {z : P2} (hz : z ∈ W) (hz0 : z.2 = 0) : z ∈ segment ℝ (0, 0) (1, 0) := by
      have hzT := n8.symm.subset (gQX (hWB hz))
      obtain ⟨y, hy, heq⟩ := hzT
      have hzy : z = y := (hRF.injective heq).symm
      subst y
      have hh := (b7C z).mp hy
      apply (bbn.ccR (by norm_num : (0 : ℝ) ≠ 1)).mpr
      exact ⟨by simpa only [uIcc_of_le zero_le_one] using ⟨hh.1, by linarith [hh.2.2]⟩,
        by simpa [bbn.height] using hz0⟩
    exact (convex_segment (𝕜 := ℝ) (0, 0) (1, 0)).segment_subset
      (j6 (hW.1 (by simp)) hp) (j6 (hW.1 (by simp)) hq)
  have dmA : ((fun z : P2 => Q.symm (T (z, 0))) '' segment ℝ p q) ⊆ edge := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, heq⟩ := qMK.symm.subset (hbase.subset ⟨z, cLD hz, rfl⟩)
    refine ⟨x, hx, (yQ (hLa hx)).symm.trans ?_⟩
    change Q.symm (A x) = Q.symm (T (z, 0))
    rw [aGz, ← heq]
  have gQV : ∀ x ∈ edge ∩ Q.source,
      (T.symm (Q x)).1 ∈ Axis ∧ (T.symm (Q x)).2 = 0 := by
    rintro x ⟨⟨y, hy, rfl⟩, _⟩
    obtain ⟨z, hz, heq⟩ := hbase.symm.subset (qMK.subset ⟨y, hy, rfl⟩)
    have hAy : Q (g y) = A y := hA (hLa hy)
    rw [hAy, ← heq, fFr]
    exact ⟨Polygon.coQ rfl rfl hz, rfl⟩
  let Other := {t : Finset E // t ∈ K.faces ∧ t.card ≤ 2 ∧ t ≠ a}
  let untouched : Other → Set X := fun t => g '' convexHull ℝ (t.val : Set E)
  have auI : ∀ t, Disjoint U (untouched t) :=
    fun t => dHc t.val t.property.1 t.property.2.1 t.property.2.2
  obtain ⟨D, H, C, _, _, _, _, _, _, _, _, _, bJ2, hC, hCU, aae, hHC, hHU,
      apQ, aNc, hfix, himage, aJE, bqZ, abZ, mDU⟩ :=
    aaoW e he Q hQ T hW hpq hp hq hup df6
      (by simpa only [union_comm] using hB) hU hzero bqC bcj hjcd
      dmA gQV hfinite untouched auI
  obtain ⟨r, _, hCr, b26⟩ := aae
  have hsupport : edge ∩ C ⊆ j '' segment ℝ p q := by
    rw [hCr]
    simpa only [aGz] using
      qMz Q T bJ2 b26 gQV
  have hnew : Disjoint C (edge ∩ (H.symm '' Sigma)) := by
    apply disjoint_left.mpr
    intro x hxC aUm
    have ajL := aJE.subset aUm
    have cVa : x ∈ ({j c, j d} : Set X) := bcj.subset
      ⟨by simpa only [aGz] using hsupport ⟨aUm.1, hxC⟩, ajL.1.2⟩
    exact ajL.2 cVa
  refine ⟨H, C, U, hU, hC, hCU, hUZ, hUV, dHc, hHC, hHU, apQ, aNc,
    ?_, ?_, aJE, bqZ, ?_, ?_, ?_, ?_, hsupport, hnew⟩
  · simpa only [aGz] using hfix
  · simpa only [aGz] using himage
  · exact fun x hx => hHU x (fun hxU => disjoint_left.mp hUZ hxU hx)
  · exact fun x hx => hHU x (fun hxU => disjoint_left.mp hUV hxU hx)
  · intro t ht ht2 hta
    exact abZ ⟨t, ht, ht2, hta⟩
  · intro t ht ht2 hta
    exact mDU ⟨t, ht, ht2, hta⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aao1
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S U : Set X}
    (s : oG e S)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qe C ∧ C ⊆ U ∧ EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (oG e (G '' S)) ∧ p ∉ G '' S := by
  classical
  obtain ⟨i, hpi⟩ := hcover p
  let B := e i
  let O := B '' (U ∩ B.source)
  have hO : IsOpen O := B.isOpen_image_of_subset_source
    (hU.inter B.open_source) inter_subset_right
  have hpO : B p ∈ O := ⟨p, ⟨hp, hpi⟩, rfl⟩
  obtain ⟨r, J, hr, hJ, hJs, hJO, _, _⟩ :=
    SimplicialComplex.ef5 hO hpO
  have hJB : J.space ⊆ B.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hJO hx
    exact B.map_source hy.2
  have hpJ : B p ∈ interior J.space := by
    rw [hJs]
    exact ball_subset_interior_closedBall (mem_ball_self (by positivity : 0 < 3 * r))
  have hcv : Convex ℝ J.space := hJs.symm ▸ convex_closedBall (B p) (3 * r)
  obtain ⟨P, hP, hPs, hPc, hlocal⟩ := s.dHM B (fun j => he j i) J hJ hJB
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  obtain ⟨D, hD, hDs⟩ := J.fsM hJ hcv
  obtain ⟨P0, hP0, bgh⟩ := P.a2f D hP hD
  have cD0 : P0.space = P.space ∩ frontier J.space := by rw [bgh, hDs]
  obtain ⟨T, hT, hTs⟩ :=
    SimplicialComplex.eBB (B p) (le_refl (0 : ℝ))
  have ds7 : T.space = {B p} := by simpa only [closedBall_zero] using hTs
  have hTv : T.vertices ⊆ {B p} := T.vertices_subset_space.trans ds7.subset
  have hpT : B p ∈ T.vertices := by
    obtain ⟨a, ha, _⟩ := SimplicialComplex.mem_space_iff.mp
      (ds7.symm.subset (mem_singleton (B p)))
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces ha
    have hvT : v ∈ T.vertices := T.down_closed ha
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact (mem_singleton_iff.mp (hTv hvT)) ▸ hvT
  have hTc (a : Finset V3) (ha : a ∈ T.faces) : a.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (mem_singleton_iff.mp (ds7.subset (T.subset_space ha hx))).trans
      (mem_singleton_iff.mp (ds7.subset (T.subset_space ha hy))).symm
  have cVb : Disjoint P0.space T.vertices := by
    apply disjoint_left.mpr
    intro x hx hxt
    have hxp : x = B p := mem_singleton_iff.mp (hTv hxt)
    have ag8 : x ∈ frontier J.space := (cD0.subset hx).2
    exact disjoint_left.mp disjoint_interior_frontier hpJ (hxp ▸ ag8)
  obtain ⟨_, A, G, _, _, _, _, hAv, _, _, _, anQ, _, anu, apS, hGA, _⟩ :=
    iMq (by simp) e he B (fun j => he j i)
      J P P0 T hJ hP hP0 hT hcv (cD0.subset.trans inter_subset_left)
      hPJ hJB (fun _ hx => cD0.symm.subset hx) hPc cVb
      (by intro a ha hac; have h := hTc a ha; omega) S hlocal zero_lt_one
  let C := B.symm '' J.space
  have hC : Qe C := (J.adC hJ).image_of_continuousOn
    (B.symm.continuousOn.mono hJB)
  have hCU : C ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hJO hx
    rw [B.left_inv hy.2]
    exact hy.1
  refine ⟨G, C, hC, hCU, anQ, anu, apS, s.cDU G hcover anu, ?_⟩
  intro hpG
  have iMr : B.symm (B p) ∈ G '' S := by simpa only [B.left_inv hpi] using hpG
  exact disjoint_left.mp hAv ((hGA (B p) (interior_subset hpJ)).mp iMr) hpT
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
def apP {E X ι : Type*}
    [Qc E] [Qd ℝ E] [Qb X]
    (e : ι → Qa X V3) (S : Set X)
    (K : SimplicialComplex ℝ E) (g : E → X) (a : Finset E) : Prop :=
  ∀ y ∈ S ∩ (g '' convexHull ℝ (a : Set E)), ∃ (B : Qa X V3) (V : Set V3)
    (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] V3),
    (∀ i, (e i).symm.trans B ∈ jz V3) ∧
    y ∈ B.source ∧ IsOpen V ∧ B y ∈ V ∧ V ⊆ B.target ∧ F 0 = B y ∧
    (∀ z, F z ∈ V → (B.symm (F z) ∈ S ↔ z.2 = 0)) ∧
    (∀ z, F z ∈ V → (B.symm (F z) ∈ g '' convexHull ℝ (a : Set E) ↔ z.1 = 0)) ∧
    ∀ t ∈ K.faces, a ⊆ t → MapsTo g (convexHull ℝ (t : Set E)) B.source ∧
      ∃ A : E →ᴬ[ℝ] V3, EqOn (B ∘ g) A (convexHull ℝ (t : Set E))
private theorem qLd {X : Type*} [Qb X]
    (G : X ≃ₜ X) {S : Set X} {x : X} (hx : G x = x) :
    x ∈ G '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hgy⟩
    exact (G.injective (hgy.trans hx.symm)) ▸ hy
  · intro h
    exact ⟨x, h, hx⟩
theorem apP.eBn
    {E X ι : Type*} [Qc E] [Qd ℝ E] [Qb X]
    {e : ι → Qa X V3} {S C : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {a : Finset E}
    (h : apP e S K g a) (G : X ≃ₜ X)
    (hC : IsClosed C) (hCL : Disjoint C (g '' convexHull ℝ (a : Set E)))
    (hG : EqOn G id Cᶜ) :
    apP e (G '' S) K g a := by
  intro y hy
  have hyC : y ∉ C := fun hc => disjoint_left.mp hCL hc hy.2
  have hyS : y ∈ S := (qLd G (hG hyC)).mp hy.1
  obtain ⟨B, V, F, hB, hyB, hV, hyV, hVB, hF, hFS, hFL, k9⟩ := h y ⟨hyS, hy.2⟩
  let W := V ∩ (B.target ∩ B.symm ⁻¹' Cᶜ)
  refine ⟨B, W, F, hB, hyB,
    hV.inter (B.isOpen_inter_preimage_symm hC.isOpen_compl),
    ⟨hyV, B.map_source hyB, ?_⟩, (fun _ hx => hx.2.1), hF, ?_, ?_, k9⟩
  · change B.symm (B y) ∉ C
    simpa only [B.left_inv hyB] using hyC
  · intro z hz
    exact (qLd G (hG hz.2.2)).trans (hFS z hz.1)
  · intro z hz
    exact hFL z hz.1
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {X : Type*} [Qb X] [T2Space X]
theorem aaCK
    {R U : Set X} (hR : Qe R) (hRc : IsConnected R)
    (hU : IsOpen U) (hcl : closure U ⊆ R) (hf : IsConnected (frontier U)) :
    IsConnected (R \ U) := by
  have hfc : frontier U ⊆ R \ U := by
    intro x hx
    exact ⟨hcl hx.1, fun h => hx.2 (hU.interior_eq.symm ▸ h)⟩
  obtain ⟨p,hp⟩ := hf.nonempty
  have hUne : U.Nonempty := by
    by_contra h
    have heq : U = ∅ := not_nonempty_iff_eq_empty.mp h
    simp only [heq,frontier_empty,mem_empty_iff_false] at hp
  obtain ⟨q,hq⟩ := hUne
  have nZ : (R ∩ U).Nonempty := ⟨q,hcl (subset_closure hq),hq⟩
  have hall : R \ U ⊆ connectedComponentIn (R \ U) p := by
    intro x hx
    obtain ⟨y,hy,hyf⟩ :=
      Poincare.Topology.qvD hR hRc hU nZ hx
    have cW := hf.isPreconnected.subset_connectedComponentIn hyf hfc
    have edk : p ∈ connectedComponentIn (R \ U) x := by
      rw [connectedComponentIn_eq hy]
      exact cW hp
    rw [← connectedComponentIn_eq edk]
    exact mem_connectedComponentIn hx
  have heq : connectedComponentIn (R \ U) p = R \ U :=
    (connectedComponentIn_subset _ _).antisymm hall
  rw [←heq]
  exact isConnected_connectedComponentIn_iff.mpr (hfc hp)
omit [T2Space X] in
theorem qRx
    {R U : Set X} (hR : IsClosed R) (hU : IsOpen U)
    (hcl : closure U ⊆ interior R) :
    frontier (R \ U) = frontier R ∪ frontier U := by
  change frontier (R ∩ Uᶜ) = _
  rw [mDO hR hU.isClosed_compl,frontier_compl]
  have hRF : frontier R ⊆ Uᶜ := by
    intro x hx hu
    exact hx.2 (hcl (subset_closure hu))
  have hFR : frontier U ⊆ R := (frontier_subset_closure.trans hcl).trans interior_subset
  rw [inter_eq_left.mpr hRF,inter_eq_right.mpr hFR]
theorem aaCf
    {ι : Type*} (s : Finset ι) (U : ι → Set X)
    {R : Set X} (hR : Qe R) (hRc : IsConnected R)
    (hU : ∀ i ∈ s, IsOpen (U i))
    (hcl : ∀ i ∈ s, closure (U i) ⊆ interior R)
    (hf : ∀ i ∈ s, IsConnected (frontier (U i)))
    (hdis : (s : Set ι).Pairwise fun i j => Disjoint (closure (U i)) (closure (U j))) :
    Qe (R \ ⋃ i ∈ s, U i) ∧ IsConnected (R \ ⋃ i ∈ s, U i) ∧
      frontier (R \ ⋃ i ∈ s, U i) = frontier R ∪ ⋃ i ∈ s, frontier (U i) ∧
      frontier R ⊆ R \ ⋃ i ∈ s, U i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hR (And.intro hRc hR.isClosed.frontier_subset)
  | @insert i s hi ih =>
    have hUs j hj := hU j (Finset.mem_insert_of_mem hj)
    have hcls j hj := hcl j (Finset.mem_insert_of_mem hj)
    have hfs j hj := hf j (Finset.mem_insert_of_mem hj)
    have eLN : (s : Set ι).Pairwise fun j k => Disjoint (closure (U j)) (closure (U k)) :=
      hdis.mono (Finset.subset_insert i s)
    obtain ⟨hK,hKc,hKf,hKR⟩ := ih hUs hcls hfs eLN
    have hi' : i ∈ insert i s := Finset.mem_insert_self i s
    have aHg : Disjoint (closure (U i)) (⋃ j ∈ s, closure (U j)) := by
      apply disjoint_iUnion_right.mpr
      intro j
      apply disjoint_iUnion_right.mpr
      intro hj
      exact hdis hi' (Finset.mem_insert_of_mem hj) (fun hij => hi (hij ▸ hj))
    have lU : closure (U i) ⊆ interior (R \ ⋃ j ∈ s, U j) := by
      rw [sdiff_eq_compl_inter,interior_inter,interior_compl]
      intro x hx
      refine ⟨?_,hcl i hi' hx⟩
      rw [s.closure_biUnion]
      exact fun hh => disjoint_left.mp aHg hx hh
    have aaCM := aaCK hK hKc (hU i hi')
      (lU.trans interior_subset) (hf i hi')
    have aaCN := qRx hK.isClosed (hU i hi') lU
    have heq : R \ ⋃ j ∈ insert i s, U j = (R \ ⋃ j ∈ s, U j) \ U i := by
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      ext x
      simp only [mem_sdiff,mem_union,not_or]
      tauto
    rw [heq]
    refine ⟨hK.diff (hU i hi'),aaCM,?_,?_⟩
    · rw [aaCN,hKf]
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      ac_rfl
    · intro x hx
      exact ⟨hKR hx,fun hu => hx.2 (hcl i hi' (subset_closure hu))⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.ccZ
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
private theorem aaJB
    {X ι : Type*} (E : Bool → Type*) [Qb X] [T2Space X]
    [∀ i, Qc (E i)] [∀ i, Qd ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (D U W : ∀ i, Set (E i)) (a b : ∀ i, E i) (f : ∀ i, E i → X)
    (hD : ∀ i, c8 P2 (D i) (U i ∪ W i))
    (hU : ∀ i, c8 ℝ (U i) {a i, b i})
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hUW : ∀ i, U i ∩ W i = {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (hf : ∀ i, e5 e (f i) (D i)) (hfi : ∀ i, InjOn (f i) (D i))
    (himage : f false '' W false = f true '' W true)
    (ha : f false (a false) = f true (a true))
    (hb : f false (b false) = f true (b true)) :
    ∃ C : ∀ i, half i ≃ₜ D i, (∀ i, (C i).f8) ∧
      (∀ x : aAh,
        f false (C false ⟨x, (cL0 false).1 (egR false x.property)⟩) =
        f true (C true ⟨x, (cL0 true).1 (egR true x.property)⟩)) ∧
      (∀ i (x : half i), (C i x : E i) ∈ U i ↔ (x : P2) ∈ frontier whole) ∧
      ∀ i (x : half i), (C i x : E i) ∈ W i ↔ (x : P2) ∈ aAh := by
  have hWD (i : Bool) : W i ⊆ D i := subset_union_right.trans (hD i).1
  have hfW (i : Bool) : e5 e (f i) (W i) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJW, _⟩, _⟩, _⟩ := hW i
    exact hJW ▸ (hf i).restrict_finite J hJ (hJW.subset.trans (hWD i))
  obtain ⟨r, hr, hrv⟩ := keo he (hW false) (hW true)
    (hfW false) (hfW true) ((hfi false).mono (hWD false))
    ((hfi true).mono (hWD true)) himage
  obtain ⟨w₀, hw₀, ftY, ftZ⟩ := (hW false).aDH (hab false)
  let w : ∀ i, unitInterval ≃ₜ W i := Bool.rec w₀ (w₀.trans r)
  have hw (i : Bool) : (w i).f8 := by
    cases i
    · exact hw₀
    · exact hw₀.trans hr
  have hwa (i : Bool) : (w i 0 : E i) = a i := by
    cases i
    · exact ftY
    · apply hfi true (hWD true (w true 0).property) (hWD true ((hW true).1 (by simp)))
      exact (hrv (w₀ 0)).symm.trans ((congrArg (f false) ftY).trans ha)
  have hwb (i : Bool) : (w i 1 : E i) = b i := by
    cases i
    · exact ftZ
    · apply hfi true (hWD true (w true 1).property) (hWD true ((hW true).1 (by simp)))
      exact (hrv (w₀ 1)).symm.trans ((congrArg (f false) ftZ).trans hb)
  obtain ⟨v, hv, hv0, hv1⟩ := dIi.aDH
    (show ((0, 1) : P2) ≠ (0, 0) by norm_num)
  obtain ⟨V, hV⟩ := qUd
  let q (i : Bool) : aAh ≃ₜ W i := v.symm.trans (w i)
  have hq (i : Bool) : (q i).f8 := hv.symm.trans (hw i)
  have hq0 (i : Bool) : (q i ⟨(0, 1), dIi.1 (by simp)⟩ : E i) = a i := by
    have h0 : (⟨(0, 1), dIi.1 (by simp)⟩ : aAh) = v 0 := Subtype.ext hv0.symm
    simp only [h0, q, Homeomorph.trans_apply, v.symm_apply_apply, hwa]
  have hq1 (i : Bool) : (q i ⟨(0, 0), dIi.1 (by simp)⟩ : E i) = b i := by
    have h1 : (⟨(0, 0), dIi.1 (by simp)⟩ : aAh) = v 1 := Subtype.ext hv1.symm
    simp only [h1, q, Homeomorph.trans_apply, v.symm_apply_apply, hwb]
  have hex (i : Bool) := kfa
    ((hV i).2.1.symm ▸ cL0 i) (hD i) (hV i).1 dIi (hU i)
    (hV i).2.2.1 (hUW i) (q i) (hq i) (hq0 i) (hq1 i)
  choose C hC e1w hCU hCW using hex
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro x
    rw [e1w false x, e1w true x]
    exact hrv (w₀ (v.symm x))
  · intro i x
    exact (hCU i x).symm.trans ((hV i).2.2.2 x x.property).symm
  · exact fun i x ↦ (hCW i x).symm
theorem aaG0
    {X ι : Type*} (E : Bool → Type*) [Qb X] [T2Space X]
    [∀ i, Qc (E i)] [∀ i, Qd ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (D U W : ∀ i, Set (E i)) (a b : ∀ i, E i) (f : ∀ i, E i → X)
    (hD : ∀ i, c8 P2 (D i) (U i ∪ W i))
    (hU : ∀ i, c8 ℝ (U i) {a i, b i})
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hUW : ∀ i, U i ∩ W i = {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (hf : ∀ i, e5 e (f i) (D i)) (hfi : ∀ i, InjOn (f i) (D i))
    (himage : f false '' W false = f true '' W true)
    (ha : f false (a false) = f true (a true))
    (hb : f false (b false) = f true (b true))
    (kS : (f false '' D false) ∩ (f true '' D true) = f false '' W false) :
    ∃ k : P2 → X, e5 e k whole ∧ InjOn k whole ∧
      Topology.IsEmbedding (fun x : whole ↦ k x) ∧
      (∀ i, k '' half i = f i '' D i) ∧
      ∀ i, k '' (half i ∩ frontier whole) = f i '' U i := by
  obtain ⟨C, hC, e1w, hCU, hCW⟩ := aaJB E he D U W a b f
    hD hU hW hUW hab hf hfi himage ha hb
  choose v hv atL using hC
  have kF (i : Bool) : ∃ L : SimplicialComplex ℝ P2,
      L.faces.Finite ∧ L.space = half i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := cL0 i
    exact ⟨L, hL, hLs⟩
  choose L hL hLs using kF
  have aBr (i : Bool) : MapsTo (v i) (half i) (D i) := by
    intro x hx
    rw [← atL i ⟨x, hx⟩]
    exact (C i ⟨x, hx⟩).property
  have hvi (i : Bool) : InjOn (v i) (half i) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((C i).injective (Subtype.ext
      ((atL i ⟨x, hx⟩).trans (hxy.trans (atL i ⟨y, hy⟩).symm))))
  have bJC (i : Bool) : v i '' half i = D i := by
    apply Subset.antisymm (image_subset_iff.mpr (aBr i))
    intro y hy
    obtain ⟨x, hx⟩ := (C i).surjective ⟨y, hy⟩
    exact ⟨x, x.property, (atL i x).symm.trans (congrArg Subtype.val hx)⟩
  have hfv (i : Bool) : e5 e (f i ∘ v i) (L i).space :=
    (hf i).afH (L i) (hL i) ((hLs i).symm ▸ hv i)
      (fun _ hx ↦ aBr i ((hLs i).subset hx))
  have hagree (x : P2) (hx : x ∈ aAh) : f false (v false x) = f true (v true x) := by
    have hx₀ := (cL0 false).1 (egR false hx)
    have hx₁ := (cL0 true).1 (egR true hx)
    rw [← atL false ⟨x, hx₀⟩, ← atL true ⟨x, hx₁⟩]
    exact e1w ⟨x, hx⟩
  obtain ⟨k, hk, hk₀, hk₁⟩ := _root_.dO.bJ8 he
    (L false) (L true) (hL false) (hL true) (hfv false) (hfv true)
    (fun x hx hy ↦ hagree x (qUe.subset ⟨(hLs false).subset hx, (hLs true).subset hy⟩))
  have bUQ (i : Bool) : EqOn k (f i ∘ v i) (half i) := by
    cases i
    · exact hLs false ▸ hk₀
    · exact hLs true ▸ hk₁
  have bhZ : e5 e k whole := by
    simpa only [hLs, egN] using hk
  have aPp (x y : P2) (hx : x ∈ half false) (hy : y ∈ half true)
      (hxy : f false (v false x) = f true (v true y)) : x = y := by
    obtain ⟨z, hz, hzx⟩ := kS.subset
      ⟨⟨v false x, aBr false hx, rfl⟩, ⟨v true y, aBr true hy, hxy.symm⟩⟩
    have bcz : z = v false x := hfi false ((hD false).1 (Or.inr hz))
      (aBr false hx) hzx
    have mKv : v false x ∈ W false := bcz ▸ hz
    have hxW : x ∈ aAh := (hCW false ⟨x, hx⟩).mp ((atL false ⟨x, hx⟩).symm ▸ mKv)
    have hx₁ := (cL0 true).1 (egR true hxW)
    exact hvi true hx₁ hy (hfi true (aBr true hx₁) (aBr true hy)
      ((hagree x hxW).symm.trans hxy))
  have hki : InjOn k whole := by
    intro x hx y hy hxy
    rcases egN.symm.subset hx with hx | hx <;>
      rcases egN.symm.subset hy with hy | hy
    · exact hvi false hx hy (hfi false (aBr false hx) (aBr false hy)
        ((bUQ false hx).symm.trans (hxy.trans (bUQ false hy))))
    · exact aPp x y hx hy ((bUQ false hx).symm.trans (hxy.trans (bUQ true hy)))
    · exact (aPp y x hy hx ((bUQ false hy).symm.trans
        (hxy.symm.trans (bUQ true hx)))).symm
    · exact hvi true hx hy (hfi true (aBr true hx) (aBr true hy)
        ((bUQ true hx).symm.trans (hxy.trans (bUQ true hy))))
  let : CompactSpace whole := isCompact_iff_compactSpace.mp gR7.isCompact
  have hke := (bhZ.continuousOn.domRestrict.isClosedEmbedding
    (fun x y hxy ↦ Subtype.ext (hki x.property y.property hxy))).isEmbedding
  have hvU (i : Bool) (x : P2) (hx : x ∈ half i) :
      v i x ∈ U i ↔ x ∈ frontier whole := by
    rw [← atL i ⟨x, hx⟩]
    exact hCU i ⟨x, hx⟩
  refine ⟨k, bhZ, hki, hke, ?_, ?_⟩
  · intro i
    rw [image_congr (bUQ i), image_comp, bJC i]
  · intro i
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨v i x, (hvU i x hx.1).mpr hx.2, (bUQ i hx.1).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := (bJC i).symm.subset ((hD i).1 (Or.inl hy))
      exact ⟨x, ⟨hx, (hvU i x hx).mp (hxy.symm ▸ hy)⟩,
        (bUQ i hx).trans (congrArg (f i) hxy)⟩
end PoincareMT.aY.dO.Annuli.ccZ
end
section
set_option maxHeartbeats 1600000
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aarD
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
      ∃ (_FP : SimplicialComplex.cwo P N)
        (_FM : SimplicialComplex.cwo M N),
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
      (∀ a ∈ P.faces, ∃ b ∈ P.faces, a ⊆ b ∧ b.card = 4) ∧
      (∀ a ∈ M.faces, ∃ b ∈ M.faces, a ⊆ b ∧ b.card = 4) ∧
      (∀ a ∈ N.faces, a.card = 3 →
        {b : Finset (t → ℝ × V3) | b ∈ P.faces ∧ b.card = 4 ∧ a ⊆ b}.ncard = 1 ∧
        {b : Finset (t → ℝ × V3) | b ∈ M.faces ∧ b.card = 4 ∧ a ⊆ b}.ncard = 1) ∧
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
  obtain ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN,
    hFc, hF, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter,
    dtd, e0t, ac6⟩ := s.aarQ hR he hSR
  let : Fintype K.faces := hK.fintype
  let : Fintype P.faces := hP.fintype
  let : Fintype M.faces := hM.fintype
  let : Fintype N.faces := hN.fintype
  have hNK : N ≤ K := fun _ ha => hTK (hNT ha)
  have hPK : P ≤ K := fun _ ha => hTK (hPT ha)
  have hMK : M ≤ K := fun _ ha => hTK (hMT ha)
  have abp : ∀ p : N.vertices,
      (∃ f : (t → ℝ × V3) → V3,
        (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
        f p 0 = 0 ∧ f p ∈ interior (f '' (K.jZ p).space) ∧
        (P.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ f z 0}) ∧
      (∃ f : (t → ℝ × V3) → V3,
        (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
        f p 0 = 0 ∧ f p ∈ interior (f '' (K.jZ p).space) ∧
        (M.jZ p).space = (K.jZ p).space ∩ {z | 0 ≤ f z 0}) := by
    intro p
    obtain ⟨_, _, _, hf, hinj, _, hint, oq, _, _, dej, dXE, _⟩ := ac6 p
    have hpK : (p : t → ℝ × V3) ∈ K.vertices := hNK p.property
    have aJo : (p : t → ℝ × V3) ∈ (K.jZ p).space := by
      apply (K.jZ p).vertices_subset_space
      refine ⟨hpK, ?_⟩
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
      exact hpK
    have hzero : (B p (g p)) 0 = 0 :=
      (oq p aJo).1.mp (N.vertices_subset_space p.property)
    refine ⟨⟨fun z => B p (g z), hf, hinj, hzero, hint, dej⟩, ?_⟩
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
    have iM3 : (M.jZ p).space =
        (K.jZ p).space ∩ {z | 0 ≤ f z 0} := by
      change (M.jZ p).space =
        (K.jZ p).space ∩ {z | 0 ≤ -((B p (g z)) 0)}
      simpa only [neg_nonneg] using dXE
    exact ⟨f, hfneg, iM2, mEI, e0u, iM3⟩
  have iM0 := K.qOc T P N hK hTK hPT hNP
    hPf hTf (fun p => (abp p).1)
  have b3d := K.qOc T M N hK hTK hMT hNM
    hMf hTf (fun p => (abp p).2)
  have bGX : ∀ a ∈ N.faces, a.card = 3 →
      {b : Finset (t → ℝ × V3) | b ∈ P.faces ∧ b.card = 4 ∧ a ⊆ b}.ncard = 1 ∧
      {b : Finset (t → ℝ × V3) | b ∈ M.faces ∧ b.card = 4 ∧ a ⊆ b}.ncard = 1 := by
    intro a ha hac
    obtain ⟨p, hpa⟩ := N.nonempty_of_mem_faces ha
    let pN : N.vertices := ⟨p, N.ala ha hpa⟩
    obtain ⟨_, _, _, hf, hinj, _, hint, _, _, _, dej, dXE, bUJ, _⟩ := ac6 pN
    have hcover : ∀ b ∈ (K.jZ p).faces, b ∈ P.faces ∨ b ∈ M.faces := by
      intro b hb
      exact q7 b (hTf.symm.subset (mem_iUnion.mpr ⟨pN, hb⟩))
    have aKZ := K.qOd N P M hK hPK hMK
      hNP hNM ha hac hpa hf hinj hint dej dXE bUJ hcover
    simpa only [P.a7d, M.a7d,
      hac, Nat.reduceAdd] using aKZ
  obtain ⟨FP⟩ := P.mEJ N hNP iM0 dtd
    (fun a ha hac => (bGX a ha hac).1)
  obtain ⟨FM⟩ := M.mEJ N hNM b3d dtd
    (fun a ha hac => (bGX a ha hac).2)
  exact ⟨t, F, K, L, N, T, P, M, H, g, W, Rp, Rn, B, hK, hT, hP, hM, hN, FP, FM,
    hFc, hF, hLK, hTK, hNT, hPT, hMT, hNP, hNM,
    hLf, hNf, hPf, hMf, cLI, hKs, hLs, hNs, hHF, hgc, hg, abw,
    hW, hSW, hu, hi, hTf, hTs, hTW, hPs, hMs, egf, egg, q7, hinter,
    dtd, e0t, iM0, b3d, bGX, ac6⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) (1/8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7/8) 1
theorem aar6
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} (c : V3 × ℝ → X)
    (hc : e5 e c (Sphere ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (Sphere ×ˢ Icc (-1 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (Q : (Sphere ×ˢ J : Set (V3 × ℝ)) ≃ₜ T) (f : V3 → X),
      Q.f8 ∧
      (∀ z : (Sphere ×ˢ J : Set (V3 × ℝ)), ‖(Q z : V3)‖ = 1-(z : V3 × ℝ).2) ∧
      e5 e f T ∧ InjOn f T ∧
      f '' T = c '' (Sphere ×ˢ Icc (-δ) δ) ∧
      ∀ z : (Sphere ×ˢ J : Set (V3 × ℝ)),
        f (Q z) = c ((z : V3 × ℝ).1,16*δ*(z : V3 × ℝ).2-δ) := by
  obtain ⟨K,hK,hKs⟩ := a2d (ι := Fin 3)
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := aa2 zero_lt_one
  let a : ℝ →ᴬ[ℝ] ℝ :=
    (2*δ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ δ
  have axv (t : ℝ) : a t = 2*δ*t-δ := rfl
  have ha : fF a I := ⟨L,hL,hLs,L.wY a⟩
  have hid : fF (id : V3 → V3) K.space :=
    ⟨K,hK,rfl,K.wY (ContinuousAffineMap.id ℝ V3)⟩
  have hprod : fF (Prod.map id a) (K.space ×ˢ I) := hid.prodMap ha
  have hmaps (z : V3 × ℝ) (hz : z ∈ K.space ×ˢ I) :
      Prod.map id a z ∈ Sphere ×ˢ Icc (-1 : ℝ) 1 := by
    refine ⟨hKs.subset hz.1,?_,?_⟩ <;> dsimp [a] <;> nlinarith [hz.2.1,hz.2.2]
  let d := c ∘ Prod.map id a
  have hd : e5 e d (K.space ×ˢ I) := by
    obtain ⟨M,hM,hMs,q7⟩ := hprod
    rw [←hMs]
    exact hc.afH M hM ⟨M,hM,rfl,q7⟩
      (fun z hz => hmaps z (hMs.subset hz))
  have hdi : InjOn d (K.space ×ˢ I) := by
    intro z hz w hw hzw
    have h := hci (hmaps z hz) (hmaps w hw) hzw
    apply Prod.ext
    · simpa only [Prod.map_fst,id_eq] using congrArg Prod.fst h
    have ht := congrArg Prod.snd h
    change a z.2 = a w.2 at ht
    rw [axv,axv] at ht
    nlinarith
  have hcompact : Qe (K.space ×ˢ I) := (K.adC hK).prod isCompact_Icc
  let : CompactSpace (K.space ×ˢ I : Set (V3 × ℝ)) := isCompact_iff_compactSpace.mp hcompact
  have hemb : Topology.IsEmbedding (fun z : (K.space ×ˢ I : Set (V3 × ℝ)) => d z) :=
    (hd.continuousOn.domRestrict.isClosedEmbedding
      (fun z w h => Subtype.ext (hdi z.property w.property h))).isEmbedding
  let q := Homeomorph.setCongr hKs.symm
  have hq : q.f8 :=
    ⟨id,⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ V3)⟩,fun _ => rfl⟩
  obtain ⟨Q,hQ,_,clL,_⟩ := f6l
  obtain ⟨f,hf,hfi,himage,hvalue⟩ := kc4 K d hd hemb q hq Q hQ
    (show (0 : ℝ) < 1 by norm_num) (le_refl 1)
  refine ⟨Q,f,hQ,clL,hf,hfi,?_,?_⟩
  · rw [himage]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨(z.1,a z.2),⟨hKs.subset hz.1,?_,?_⟩,rfl⟩ <;>
        rw [axv] <;> nlinarith [hz.2.1,hz.2.2]
    · rintro _ ⟨z,hz,rfl⟩
      let u := (z.2+δ)/(2*δ)
      have hu : u ∈ I := ⟨div_nonneg (by linarith [hz.2.1]) (by positivity),
        (div_le_iff₀ (by positivity : 0 < 2*δ)).mpr (by linarith [hz.2.2])⟩
      refine ⟨(z.1,u),⟨hKs.symm.subset hz.1,hu⟩,?_⟩
      change c (z.1,a u) = c z
      congr 1
      apply Prod.ext
      · rfl
      rw [axv]
      dsimp [u]
      field_simp
      ring
  · intro z
    rw [hvalue]
    change c ((z : V3 × ℝ).1,a (8*1*(z : V3 × ℝ).2)) = _
    congr 1
    apply Prod.ext
    · rfl
    rw [axv]
    ring
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaui
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (hU : IsOpen U) (p q : V3) (hpq : p ≠ q)
    (htarget : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ B.target)
    (hpS : B.symm p ∉ (⋃ i, S i)) (hqS : B.symm q ∉ (⋃ i, S i))
    (mJ : ∀ t ∈ Ioo (0 : ℝ) 1, B.symm (AffineMap.lineMap p q t) ∈ U) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qe C ∧ C ⊆ U ∧ EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (G '' S i)) ∧
      ((G '' (⋃ i, S i)) ∩ (B.symm '' segment ℝ p q)).Finite ∧
      ∀ x ∈ segment ℝ p q, B.symm x ∈ G '' (⋃ i, S i) →
        ∃ (V : Set V3) (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ B.target ∧ F 0 = x ∧
          (∀ z, F z ∈ V → (B.symm (F z) ∈ G '' (⋃ i, S i) ↔ z.2 = 0)) ∧
          ∀ z, F z ∈ V → (F z ∈ segment ℝ p q ↔ z.1 = 0) := by
  classical
  have hS : IsClosed (⋃ i, S i) := isClosed_iUnion_of_finite (fun i => (sS i).isCompact.isClosed)
  obtain ⟨_, _, _, _, J, _, _, _, _, _, hJ, _, hcv, hJB, hJU,
      axW, _, _, cW⟩ :=
    kdc (by simp) B hS hU p q hpq
      htarget hpS hqS mJ
  obtain ⟨P, hP, hPs, hPc, hlocal, _⟩ := f6k S sS hdis B hB J hJ hJB
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  obtain ⟨D, hD, hDs⟩ := J.fsM hJ hcv
  obtain ⟨P0, hP0, bgh⟩ := P.a2f D hP hD
  have cD0 : P0.space = P.space ∩ frontier J.space := by rw [bgh, hDs]
  have ego : segment ℝ p q ⊆ B.target := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact htarget t ht
  have cVb : Disjoint P0.space (segment ℝ p q) := by
    apply disjoint_left.mpr
    intro x hx hxe
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset hxe
    have hxp := cD0.subset hx
    exact cW t ht hxp.2 ((hlocal _ (hPJ hxp.1)).mpr hxp.1)
  obtain ⟨T, hT, hTf, hTs⟩ :=
    SimplicialComplex.gQZ (fun _ : Unit => p)
      (fun _ : Unit => q) (fun _ => hpq)
      (by intro i j; simp only [inter_self, convexHull_pair]; exact subset_refl _)
  have b0B : T.space = segment ℝ p q := by simpa only [iUnion_const] using hTs
  have hpair : ({p, q} : Finset V3) ∈ T.faces :=
    (hTf _).mpr ⟨by simp, (), subset_refl _⟩
  have iNv : ({p, q} : Finset V3).card = 2 := by simp [hpq]
  have f6r : convexHull ℝ (({p, q} : Finset V3) : Set V3) = segment ℝ p q := by
    simp only [Finset.coe_pair, convexHull_pair]
  have hTv : T.vertices ⊆ segment ℝ p q := T.vertices_subset_space.trans b0B.subset
  have aeu : Disjoint P0.space T.vertices := cVb.mono_right hTv
  have alO (a : Finset V3) (ha : a ∈ T.faces) (_ : a.card = 2) :
      (P0.space ∩ convexHull ℝ (a : Set V3)).Finite := by
    have hdis : Disjoint P0.space (convexHull ℝ (a : Set V3)) :=
      cVb.mono_right ((T.convexHull_subset_space ha).trans b0B.subset)
    rw [hdis.inter_eq]
    exact finite_empty
  obtain ⟨H, A, G, _, _, _, _, _, hAe, _, hGB, anQ, _, anu, apS,
      hGA, abp⟩ :=
    iMq (by simp) e he B hB J P P0 T
      hJ hP hP0 hT hcv (cD0.subset.trans inter_subset_left) hPJ hJB
      (fun _ hx => cD0.symm.subset hx) hPc aeu alO (⋃ i, S i) hlocal zero_lt_one
  have egp (x : V3) (hxe : x ∈ segment ℝ p q)
      (hxS : B.symm x ∈ G '' (⋃ i, S i)) : x ∈ interior J.space := by
    by_contra hxJ
    have hfix : G (B.symm x) = B.symm x := by
      rw [hGB x (ego hxe), H.outside 1 x hxJ]
    obtain ⟨y, hy, hxy⟩ := hxS
    have heq : y = B.symm x := G.injective (hxy.trans hfix.symm)
    have ajL : B.symm x ∈ (⋃ i, S i) := heq ▸ hy
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset hxe
    exact hxJ (axW t ht ajL).2
  have hfinite : (A.space ∩ segment ℝ p q).Finite := by
    simpa only [f6r] using hAe _ hpair iNv.le
  let C := B.symm '' J.space
  have hC : Qe C := (J.adC hJ).image_of_continuousOn
    (B.symm.continuousOn.mono hJB)
  refine ⟨G, C, hC, hJU, anQ, anu, apS, ⟨fun i => Classical.choice ((sS i).cDU G hcover anu)⟩, ?_, ?_⟩
  · apply (hfinite.image B.symm).subset
    rintro y ⟨hyS, x, hxe, rfl⟩
    exact ⟨x, ⟨(hGA x (interior_subset (egp x hxe hyS))).mp hyS, hxe⟩, rfl⟩
  · intro x hxe hxS
    have hxJ := egp x hxe hxS
    have hxA : x ∈ A.space := (hGA x (interior_subset hxJ)).mp hxS
    have gRo : x ∉ P0.space := fun hx => disjoint_left.mp cVb hx hxe
    obtain ⟨V, F, hV, hxV, hVB, _, hF, hFs, hFe⟩ :=
      abp _ hpair iNv x ⟨hxA, f6r.symm.subset hxe⟩ hxJ gRo
    exact ⟨V, F, hV, hxV, hVB, hF, hFs, by simpa only [f6r] using hFe⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aatu
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qe C ∧ C ⊆ U ∧ EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      Nonempty (∀ i, oG e (G '' S i)) ∧ p ∉ G '' (⋃ i, S i) := by
  classical
  obtain ⟨i, hpi⟩ := hcover p
  let B := e i
  let O := B '' (U ∩ B.source)
  have hO : IsOpen O := B.isOpen_image_of_subset_source
    (hU.inter B.open_source) inter_subset_right
  have hpO : B p ∈ O := ⟨p, ⟨hp, hpi⟩, rfl⟩
  obtain ⟨r, J, hr, hJ, hJs, hJO, _, _⟩ :=
    SimplicialComplex.ef5 hO hpO
  have hJB : J.space ⊆ B.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hJO hx
    exact B.map_source hy.2
  have hpJ : B p ∈ interior J.space := by
    rw [hJs]
    exact ball_subset_interior_closedBall (mem_ball_self (by positivity : 0 < 3 * r))
  have hcv : Convex ℝ J.space := hJs.symm ▸ convex_closedBall (B p) (3 * r)
  obtain ⟨P, hP, hPs, hPc, hlocal, _⟩ := f6k S sS hdis B (fun j => he j i) J hJ hJB
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  obtain ⟨D, hD, hDs⟩ := J.fsM hJ hcv
  obtain ⟨P0, hP0, bgh⟩ := P.a2f D hP hD
  have cD0 : P0.space = P.space ∩ frontier J.space := by rw [bgh, hDs]
  obtain ⟨T, hT, hTs⟩ :=
    SimplicialComplex.eBB (B p) (le_refl (0 : ℝ))
  have ds7 : T.space = {B p} := by simpa only [closedBall_zero] using hTs
  have hTv : T.vertices ⊆ {B p} := T.vertices_subset_space.trans ds7.subset
  have hpT : B p ∈ T.vertices := by
    obtain ⟨a, ha, _⟩ := SimplicialComplex.mem_space_iff.mp
      (ds7.symm.subset (mem_singleton (B p)))
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces ha
    have hvT : v ∈ T.vertices := T.down_closed ha
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact (mem_singleton_iff.mp (hTv hvT)) ▸ hvT
  have hTc (a : Finset V3) (ha : a ∈ T.faces) : a.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (mem_singleton_iff.mp (ds7.subset (T.subset_space ha hx))).trans
      (mem_singleton_iff.mp (ds7.subset (T.subset_space ha hy))).symm
  have cVb : Disjoint P0.space T.vertices := by
    apply disjoint_left.mpr
    intro x hx hxt
    have hxp : x = B p := mem_singleton_iff.mp (hTv hxt)
    have ag8 : x ∈ frontier J.space := (cD0.subset hx).2
    exact disjoint_left.mp disjoint_interior_frontier hpJ (hxp ▸ ag8)
  obtain ⟨_, A, G, _, _, _, _, hAv, _, _, _, anQ, _, anu, apS, hGA, _⟩ :=
    iMq (by simp) e he B (fun j => he j i)
      J P P0 T hJ hP hP0 hT hcv (cD0.subset.trans inter_subset_left)
      hPJ hJB (fun _ hx => cD0.symm.subset hx) hPc cVb
      (by intro a ha hac; have h := hTc a ha; omega) (⋃ i, S i) hlocal zero_lt_one
  let C := B.symm '' J.space
  have hC : Qe C := (J.adC hJ).image_of_continuousOn
    (B.symm.continuousOn.mono hJB)
  have hCU : C ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hJO hx
    rw [B.left_inv hy.2]
    exact hy.1
  refine ⟨G, C, hC, hCU, anQ, anu, apS, ⟨fun i => Classical.choice ((sS i).cDU G hcover anu)⟩, ?_⟩
  intro hpG
  have iMr : B.symm (B p) ∈ G '' (⋃ i, S i) := by simpa only [B.left_inv hpi] using hpG
  exact disjoint_left.mp hAv ((hGA (B p) (interior_subset hpJ)).mp iMr) hpT
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem qXf
    {X : Type*} [Qb X] {S R : Set X} {x : X}
    (B : Qa X C3) (hx : x ∈ B.source) (hBx : B x = 0)
    (hS : ∀ y ∈ B.source, y ∈ S ↔ (B y).2 = 0)
    (cW : ∀ y ∈ B.source, y ∈ frontier R ↔ (B y).1.1 = 0)
    (hreg : x ∈ closure (interior R)) : x ∈ closure (S ∩ interior R) := by
  apply _root_.mem_closure_iff.mpr
  intro O hO xQ
  have hW : IsOpen (B.target ∩ B.symm ⁻¹' O) := B.symm.isOpen_inter_preimage hO
  have hzero : (0 : C3) ∈ B.target ∩ B.symm ⁻¹' O := by
    refine ⟨hBx ▸ B.map_source hx,?_⟩
    change B.symm 0 ∈ O
    rw [←hBx,B.left_inv hx]
    exact xQ
  obtain ⟨δ,hδ,hδW⟩ := Metric.isOpen_iff.mp hW 0 hzero
  have iPN : ball (0 : C3) δ ⊆ B.target := fun z hz => (hδW hz).1
  have hU : IsOpen (B.symm '' ball (0 : C3) δ) :=
    B.symm.isOpen_image_of_subset_source isOpen_ball iPN
  have hxU : x ∈ B.symm '' ball (0 : C3) δ :=
    ⟨0,mem_ball_self hδ,by rw [←hBx,B.left_inv hx]⟩
  obtain ⟨y,⟨v,hv,rfl⟩,hyR⟩ := _root_.mem_closure_iff.mp hreg _ hU hxU
  have hvB := iPN hv
  have kf8 : v.1.1 ≠ 0 := by
    intro h
    have hfr := (cW (B.symm v) (B.map_target hvB)).mpr (by rw [B.right_inv hvB]; exact h)
    exact hfr.2 hyR
  let A : C3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ P2 ℝ)
  let Z := ball (0 : C3) δ ∩ {z : C3 | 0 < v.1.1 * A z}
  have hZcv : Convex ℝ Z := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (v.1.1 • A.toLinearMap))
  have hvZ : v ∈ Z := ⟨hv,mul_self_pos.mpr kf8⟩
  have hZB : Z ⊆ B.target := fun z hz => iPN hz.1
  have eyj : IsPreconnected (B.symm '' Z) :=
    hZcv.isPreconnected.image _ (B.continuousOn_symm.mono hZB)
  have cAi : Disjoint (B.symm '' Z) (frontier R) := by
    apply disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ chA
    have h := (cW _ (B.map_target (hZB hw))).mp chA
    rw [B.right_inv (hZB hw)] at h
    have hz := hw.2
    change 0 < v.1.1 * w.1.1 at hz
    rw [h,mul_zero] at hz
    exact lt_irrefl _ hz
  have hZin : B.symm '' Z ⊆ interior R :=
    eyj.eBI cAi ⟨B.symm v,⟨v,hvZ,rfl⟩,hyR⟩
  let q : C3 := ((v.1.1,0),0)
  have bHB : ‖q‖ = |v.1.1| := by simp [q,Prod.norm_def]
  have hnorm : |v.1.1| ≤ ‖v‖ :=
    (le_max_left |v.1.1| |v.1.2|).trans (le_max_left ‖v.1‖ ‖v.2‖)
  have aV6 : q ∈ ball (0 : C3) δ := by
    rw [mem_ball_zero_iff,bHB]
    exact hnorm.trans_lt (mem_ball_zero_iff.mp hv)
  have hqZ : q ∈ Z := ⟨aV6,mul_self_pos.mpr kf8⟩
  refine ⟨B.symm q,(hδW aV6).2,?_,hZin ⟨q,hqZ,rfl⟩⟩
  exact (hS _ (B.map_target (iPN aV6))).mpr (by rw [B.right_inv (iPN aV6)])
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aaSL
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S R O : Set X}
    (s : oG e S) (d : Fin 2 → Set V3) {r : Set V3}
    (hd : ∀ i, c8 P2 (d i) r)
    (oL : d 0 ∪ d 1 = Sphere) (hinter : d 0 ∩ d 1 = r)
    (hO : IsOpen O) (hrO : s.map '' r ⊆ O)
    (bx9 : s.map '' r ⊆ frontier R)
    (aZ6 : (S ∩ O) ∩ frontier R ⊆ s.map '' r)
    (as2 : (s.map '' r ∩ closure (S ∩ interior R)).Nonempty) :
    ∃ (i : Fin 2) (a : ℝ) (f : P2 → V3) (k q b : Set V3),
      0 < a ∧ a < 1 ∧
      fF f (closedBall (0 : P2) 1) ∧
      InjOn f (closedBall (0 : P2) 1) ∧
      f '' closedBall (0 : P2) 1 = d i ∧ f '' sphere (0 : P2) 1 = r ∧
      k = f '' closedBall (0 : P2) a ∧ q = f '' sphere (0 : P2) a ∧
      b = f '' {x : P2 | ‖x‖ ∈ Icc a 1} ∧
      c8 P2 k q ∧ k ∪ b = d i ∧ k ∩ b = q ∧
      Disjoint k r ∧ r ⊆ b ∧
      s.map '' b ⊆ S ∩ O ∧ e5 e s.map b ∧
      e5 e (s.map ∘ f) (closedBall (0 : P2) 1) ∧
      (s.map '' b) \ (s.map '' r) ⊆ interior R ∧
      s.map '' q ⊆ interior R ∧
      ∃ H : {x : P2 | ‖x‖ ∈ Icc a 1} ≃ₜ b,
        H.f8 ∧ (∀ x, (H x : V3) = f x) := by
  classical
  obtain ⟨a,f,k,q,b,z4,_,_,_,_,hcover⟩ :=
    s.qPL d hd oL hinter hO hrO
  choose ha ha1 hf hfi hfd hfr hk hq hb hkp hkb f6z hkr hrb hbO bhZ coX hsf H hH anh
    using z4
  have hdS (i : Fin 2) : d i ⊆ Sphere := by
    fin_cases i
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have hks (i) : k i ⊆ Sphere := (subset_union_left.trans (hkb i).subset).trans (hdS i)
  have hbs (i) : b i ⊆ Sphere := (subset_union_right.trans (hkb i).subset).trans (hdS i)
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hrS : r ⊆ Sphere := (hd 0).1.trans (hdS 0)
  have cLN (x : V3) (hx : x ∈ Sphere) : s.map x ∈ S := by
    rw [s.map_eq ⟨x,hx⟩]
    exact (s.parametrization ⟨x,hx⟩).property
  have hbc (i) : IsConnected ((s.map '' b i) \ (s.map '' r)) := by
    have hc : IsConnected (b i \ r) := by
      rw [hb i,←hfr i]
      exact qXu (ha i) (ha1 i)
        (hf i).continuousOn (hfi i)
    rw [←Set.InjOn.image_sdiff_subset (hsi.mono (hbs i)) (hrb i)]
    exact hc.image _ (s.afd.continuousOn.mono (sdiff_subset.trans (hbs i)))
  have kga (i) : IsClosed (s.map '' k i) :=
    ((hkp i).isCompact.image_of_continuousOn (bhZ i).continuousOn).isClosed
  obtain ⟨x,hxr,an3⟩ := as2
  have hxnot (i) : x ∉ s.map '' k i := by
    rintro ⟨z,hz,hzx⟩
    obtain ⟨y,hy,hyx⟩ := hxr
    have heq := hsi (hks i hz) (hrS hy) (hzx.trans hyx.symm)
    exact disjoint_left.mp (hkr i) hz (heq.symm ▸ hy)
  let U := ((s.map '' k 0) ∪ (s.map '' k 1))ᶜ
  have hU : IsOpen U := ((kga 0).union (kga 1)).isOpen_compl
  have hxU : x ∈ U := fun h => h.elim (hxnot 0) (hxnot 1)
  obtain ⟨y,hyU,hyS,hyR⟩ := mem_closure_iff.mp an3 U hU hxU
  have hyb : ∃ i : Fin 2, y ∈ s.map '' b i := by
    have hc := hcover.symm.subset hyS
    rcases hc with (hy | hy) | (hy | hy)
    · exact False.elim (hyU (Or.inl hy))
    · exact ⟨0,hy⟩
    · exact False.elim (hyU (Or.inr hy))
    · exact ⟨1,hy⟩
  obtain ⟨i,hyi⟩ := hyb
  have hyr : y ∉ s.map '' r := fun h => (bx9 h).2 hyR
  have efg : (s.map '' b i) \ (s.map '' r) ⊆ interior R := by
    apply (hbc i).isPreconnected.eBI
      (nZ := ⟨y,⟨hyi,hyr⟩,hyR⟩)
    apply disjoint_left.mpr
    rintro z ⟨hz,hzr⟩ avH
    obtain ⟨w,hw,rfl⟩ := hz
    exact hzr (aZ6 ⟨⟨cLN w (hbs i hw),hbO i ⟨w,hw,rfl⟩⟩,avH⟩)
  refine ⟨i,a i,f i,k i,q i,b i,ha i,ha1 i,hf i,hfi i,hfd i,hfr i,
    hk i,hq i,hb i,hkp i,hkb i,f6z i,hkr i,hrb i,?_,coX i,hsf i,efg,?_,H i,hH i,anh i⟩
  · rintro z ⟨w,hw,rfl⟩
    exact ⟨cLN w (hbs i hw),hbO i ⟨w,hw,rfl⟩⟩
  · rintro z ⟨w,hw,rfl⟩
    have mMA := (f6z i).symm.subset hw
    apply efg ⟨⟨w,mMA.2,rfl⟩,?_⟩
    rintro ⟨v,hv,hvw⟩
    have heq := hsi (hrS hv) (hks i mMA.1) hvw
    exact disjoint_left.mp (hkr i) mMA.1 (heq ▸ hv)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) (1 / 8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
theorem adW.mDC
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {D : Set X}
    (ejG : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    {eps : ℝ} (oQ : 0 < eps) (cHe : eps ≤ 1)
    (b : adW e D (c '' (L.space ×ˢ {eps})))
    (adq : D ∩ c '' (L.space ×ˢ Icc 0 eps) = c '' (L.space ×ˢ {eps})) :
    Nonempty (adW e (D ∪ c '' (L.space ×ˢ Icc 0 eps))
      (c '' (L.space ×ˢ {0}))) ∧
      D ⊆ interior (D ∪ c '' (L.space ×ˢ Icc 0 eps)) := by
  have oW (z : E × ℝ) (hz : z ∈ L.space ×ˢ I)
      (t : ℝ) (ht : t ∈ I) : c z ∈ c '' (L.space ×ˢ {t}) ↔ z.2 = t := by
    constructor
    · rintro ⟨w, hw, hweq⟩
      have hwt : w.2 = t := hw.2
      have hwI : w ∈ L.space ×ˢ I := ⟨hw.1, hwt.symm ▸ ht⟩
      have heq := hi.injective (a₁ := ⟨w, hwI⟩) (a₂ := ⟨z, hz⟩) hweq
      exact (congrArg (fun v : (L.space ×ˢ I : Set (E × ℝ)) => v.1.2) heq).symm.trans hwt
    · intro hzt
      exact ⟨z, ⟨hz.1, hzt⟩, rfl⟩
  have rtC : c '' (L.space ×ˢ {(0 : ℝ)}) ⊆ c '' (L.space ×ˢ Icc 0 eps) := by
    apply image_mono
    exact prod_mono Subset.rfl (singleton_subset_iff.mpr ⟨le_rfl, oQ.le⟩)
  have rtD : Disjoint D (c '' (L.space ×ˢ {(0 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x hxD ⟨z, hz, rfl⟩
    have cuF : z.2 = 0 := hz.2
    have hzI : z ∈ L.space ×ˢ I := ⟨hz.1, by rw [cuF]; norm_num⟩
    have a9M := adq.subset ⟨hxD, rtC ⟨z, hz, rfl⟩⟩
    have nbA := (oW z hzI eps ⟨oQ.le, cHe⟩).mp a9M
    exact oQ.ne' (nbA.symm.trans cuF)
  obtain ⟨qH, hqH, bIj⟩ := b.rtx
    lV L hL c hc hi ⟨oQ.le, cHe⟩
  obtain ⟨h, hh, _, hnorm, _⟩ := f6l
  obtain ⟨beta, A, _, hA, aam, ab9O, bso⟩ :=
    rtB h hh hnorm
  obtain ⟨f0, h0, hi0, cJJ, _, nbB⟩ := b.rtz beta A hA ab9O bso
  obtain ⟨f1, h1, hi1, cJK, i1o⟩ :=
    kc4 L c hc hi qH hqH h hh oQ cHe
  have cax (z : (Q ×ˢ J : Set (V3 × ℝ))) :
      ((qH ⟨z.1.1, z.property.1⟩ : E), 8 * eps * z.1.2) ∈ L.space ×ˢ I := by
    refine ⟨(qH ⟨z.1.1, z.property.1⟩).property, ?_, ?_⟩
    · exact mul_nonneg (mul_nonneg (by norm_num) oQ.le) z.property.2.1
    · have hz := z.property.2.2
      nlinarith
  have rtE (x : V3) (hx : x ∈ T) :
      (f1 x ∈ c '' (L.space ×ˢ {eps}) ↔ x ∈ Q0) ∧
      (f1 x ∈ c '' (L.space ×ˢ {(0 : ℝ)}) ↔ x ∈ Q) := by
    let z := h.symm ⟨x, hx⟩
    have hzx : (h z : V3) = x := congrArg Subtype.val (h.apply_symm_apply ⟨x, hx⟩)
    rw [← hzx, i1o]
    rw [oW _ (cax z) eps ⟨oQ.le, cHe⟩,
      oW _ (cax z) 0 (by norm_num)]
    change (8 * eps * z.1.2 = eps ↔ (h z : V3) ∈ Q0) ∧
      (8 * eps * z.1.2 = 0 ↔ (h z : V3) ∈ Q)
    simp only [mem_sphere_zero_iff_norm, hnorm]
    constructor <;> constructor <;> intro ht <;> nlinarith [z.property.2.1, z.property.2.2]
  have hagree : EqOn f0 f1 Q0 := by
    intro x hx
    let z : Q := beta.symm ⟨x, hx⟩
    have rtF : (beta z : V3) = x := congrArg Subtype.val (beta.apply_symm_apply ⟨x, hx⟩)
    calc
      f0 x = f0 (beta z) := congrArg f0 rtF.symm
      _ = b.map z := nbB z
      _ = c ((qH z : E), eps) := (bIj z).symm
      _ = f1 (beta z) := by
        rw [aam z, i1o]
        change c ((qH z : E), eps) = c ((qH z : E), 8 * eps * (1 / 8))
        rw [show 8 * eps * (1 / 8 : ℝ) = eps by ring]
      _ = f1 x := congrArg f1 rtF
  obtain ⟨_, ⟨K, hK, hKT, _⟩, _⟩ := hh.symm
  obtain ⟨rtG⟩ := rpS ejG lV K hK hKT
    rfl adq (rtC.trans subset_union_right) rtD
    f0 f1 h0 h1 hi0 hi1 cJJ cJK
    (fun x hx => (rtE x hx).1) (fun x hx => (rtE x hx).2) hagree
  refine ⟨⟨rtG⟩, ?_⟩
  rw [rtG.dH8]
  exact fun x hx => ⟨Or.inl hx, fun hout => disjoint_left.mp rtD hx hout⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {E X ι : Type*} [Qc E] [Qd ℝ E]
  [Qb X] [T2Space X] [PreconnectedSpace X]
  {e : ι → Qa X V3} {K : Set X}
theorem oG.ab08 (sph : oG e (frontier K))
    (hK : Qe K) (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier K) (c : E × ℝ → X)
    (hc : e5 e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (lU : MapsTo c (L.space ×ˢ I) K)
    (hbase : ∀ z : L.space, c ((z : E), 0) = HB z)
    (kZ : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier K ↔ (z : E × ℝ).2 = 0)
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 2)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      IsOpen ((Subtype.val : K → X) ⁻¹' (c '' (L.space ×ˢ Ico 0 ε)))) :
    Qe (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2)))) ∧
      IsConnected (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2)))) ∧
      interior (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2)))) =
        interior K \ (c '' (L.space ×ˢ Icc 0 (δ / 2))) ∧
      frontier (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2)))) = c '' (L.space ×ˢ {δ / 2}) ∧
      K \ (c '' (L.space ×ˢ Ico 0 (δ / 2))) ⊆ interior K ∧
      (c '' (L.space ×ˢ Icc 0 (δ / 2))) ∩
        (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2)))) = c '' (L.space ×ˢ {δ / 2}) ∧
      (c '' (L.space ×ˢ Icc 0 (δ / 2))) ∪
        (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2)))) = K ∧
      (interior (K \ (c '' (L.space ×ˢ Ico 0 (δ / 2))))).Nonempty ∧
      ∃ r : K → X, Qg r ∧ range r = K \ (c '' (L.space ×ˢ Ico 0 (δ / 2))) ∧
        ∀ x : K, (x : X) ∈ K \ (c '' (L.space ×ˢ Ico 0 (δ / 2))) → r x = x := by
  obtain ⟨x, hx⟩ := sph.isConnected.nonempty
  have dEB : L.space.Nonempty :=
    ⟨HB.symm ⟨x, hx⟩, (HB.symm ⟨x, hx⟩).property⟩
  exact ab9L (δ := δ) hK (sph.aXh hK)
    (L.adC hL) dEB HB c hc.continuousOn hi lU hbase kZ
    (half_pos hδ) (by linarith) (by linarith) (hopen (δ / 2) (half_pos hδ) (by linarith))
theorem ab9M :
    ConnectedSpace (lY (Fin 2) (Fin 1)
      (afI (Fin 1))) := by
  let : ConnectedSpace ((Fin 1 → ℝ) ⧸
      Submodule.toAddSubgroup (afI (Fin 1))) :=
    a4X.connectedSpace_iff.mpr inferInstance
  change ConnectedSpace (V2 × ((Fin 1 → ℝ) ⧸
    Submodule.toAddSubgroup (afI (Fin 1))))
  infer_instance
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V3) 1
local notation "Q0" => sphere (0 : V3) (7 / 8)
local notation "J" => Icc (0 : ℝ) (1 / 8)
local notation "I" => Icc (0 : ℝ) 1
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7 / 8) 1
variable {E X : Type*} [Qc E] [Qd ℝ E]
  [Qb X] {K : Set X}
theorem ab9t
    (L : SimplicialComplex ℝ E) (c : E × ℝ → X)
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (kZ : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier K ↔ (z : E × ℝ).2 = 0)
    (qH : Q ≃ₜ L.space) (h : (Q ×ˢ J : Set (V3 × ℝ)) ≃ₜ T)
    (hnorm : ∀ z : (Q ×ˢ J : Set (V3 × ℝ)),
      ‖(h z : V3)‖ = 1 - (z : V3 × ℝ).2)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (f : V3 → X)
    (hvalue : ∀ z : (Q ×ˢ J : Set (V3 × ℝ)),
      f (h z) = c ((qH ⟨(z : V3 × ℝ).1, z.property.1⟩ : E),
        8 * ε * (z : V3 × ℝ).2)) :
    (∀ x ∈ T, f x ∈ c '' (L.space ×ˢ {ε}) ↔ x ∈ Q0) ∧
      ∀ x ∈ T, f x ∈ frontier K ↔ x ∈ Q := by
  have jg : 0 < 8 * ε := by positivity
  let A (z : (Q ×ˢ J : Set (V3 × ℝ))) : E × ℝ :=
    ((qH ⟨(z : V3 × ℝ).1, z.property.1⟩ : E), 8 * ε * (z : V3 × ℝ).2)
  have hA (z : (Q ×ˢ J : Set (V3 × ℝ))) : A z ∈ L.space ×ˢ I := by
    refine ⟨(qH ⟨(z : V3 × ℝ).1, z.property.1⟩).property,
      mul_nonneg jg.le z.property.2.1, ?_⟩
    have hb : 8 * ε * (z : V3 × ℝ).2 ≤ ε := by nlinarith [z.property.2.2]
    exact hb.trans hε1
  have oW (z : (Q ×ˢ J : Set (V3 × ℝ))) :
      f (h z) ∈ c '' (L.space ×ˢ {ε}) ↔ (z : V3 × ℝ).2 = 1 / 8 := by
    rw [hvalue]
    constructor
    · rintro ⟨w, hw, hweq⟩
      have chQ : w.2 = ε := mem_singleton_iff.mp hw.2
      have hwI : w ∈ L.space ×ˢ I := by
        refine ⟨hw.1, ?_⟩
        rw [chQ]
        exact ⟨hε.le, hε1⟩
      have heq := hi.injective (a₁ := ⟨w, hwI⟩) (a₂ := ⟨A z, hA z⟩) hweq
      have htime : w.2 = 8 * ε * (z : V3 × ℝ).2 :=
        congrArg (fun v : (L.space ×ˢ I : Set (E × ℝ)) => v.1.2) heq
      apply mul_left_cancel₀ jg.ne'
      rw [← htime, chQ]
      ring
    · intro ht
      refine ⟨A z, ⟨(hA z).1, ?_⟩, rfl⟩
      change 8 * ε * (z : V3 × ℝ).2 = ε
      rw [ht]
      ring
  have cW (z : (Q ×ˢ J : Set (V3 × ℝ))) :
      f (h z) ∈ frontier K ↔ (z : V3 × ℝ).2 = 0 := by
    rw [hvalue]
    apply (kZ ⟨A z, hA z⟩).trans
    constructor
    · exact fun ht => (mul_eq_zero.mp ht).resolve_left jg.ne'
    · intro ht
      change 8 * ε * (z : V3 × ℝ).2 = 0
      rw [ht, mul_zero]
  have hinner (z : (Q ×ˢ J : Set (V3 × ℝ))) :
      (z : V3 × ℝ).2 = 1 / 8 ↔ (h z : V3) ∈ Q0 := by
    rw [mem_sphere_zero_iff_norm, hnorm]
    constructor <;> intro hz <;> linarith
  have o9 (z : (Q ×ˢ J : Set (V3 × ℝ))) :
      (z : V3 × ℝ).2 = 0 ↔ (h z : V3) ∈ Q := by
    rw [mem_sphere_zero_iff_norm, hnorm]
    constructor <;> intro hz <;> linarith
  constructor
  · intro x hx
    have hiff := (oW (h.symm ⟨x, hx⟩)).trans (hinner (h.symm ⟨x, hx⟩))
    simpa only [h.apply_symm_apply] using hiff
  · intro x hx
    have hiff := (cW (h.symm ⟨x, hx⟩)).trans (o9 (h.symm ⟨x, hx⟩))
    simpa only [h.apply_symm_apply] using hiff
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.cc0
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X}
theorem ab2l (M : cc0 e R) :
    M.eCi.f8 := by
  let E := M.eCj → ℝ × V3
  let z : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 0)
  have hz : fF z M.aeM.space :=
    (M.aeM.wY z).afb M.mJX
  exact ⟨fun x => M.collar (x, 0),
    M.iOZ.comp hz (fun _ hx => ⟨hx, le_rfl, zero_le_one⟩),
    fun x => (M.cUP x).symm⟩
theorem ab2n (M : cc0 e R) :
    ∃ (D : Set (M.vertices → ℝ × V3)) (H : M.complex.space ≃ₜ D),
      H.f8 ∧ D ⊆ M.complex.space ∧ Disjoint D M.boundary.space ∧
      (∀ x : M.aeM.space,
        (H ⟨M.eCi x,
          SimplicialComplex.zV M.boundary_le
            (M.eCi x).property⟩ : M.vertices → ℝ × V3) =
          M.collar ((x : M.eCj → ℝ × V3), 1 / 2)) ∧
      ∀ z ∈ M.aeM.space ×ˢ I,
        M.collar z ∈ D ↔ (1 / 2 : ℝ) ≤ z.2 := by
  obtain ⟨D, H, hH, hDK, cCZ, _, aSe⟩ :=
    dO.keT M.complex M.aeM M.finite
      M.mJX M.collar M.iOZ M.dck M.d8f M.bMk
  have hDA : Disjoint D M.boundary.space := by
    apply Set.disjoint_left.mpr
    intro y hyD hyA
    obtain ⟨x, hx⟩ := M.eCi.surjective ⟨y, hyA⟩
    have hc : M.collar ((x : M.eCj → ℝ × V3), 0) = y :=
      (M.cUP x).trans (congrArg Subtype.val hx)
    have h := (aSe _ ⟨x.property, le_rfl, zero_le_one⟩).mp (hc.symm ▸ hyD)
    norm_num at h
  refine ⟨D, H, hH, hDK, hDA, ?_, aSe⟩
  intro x
  have h := cCZ ((x : M.eCj → ℝ × V3), 0)
    ⟨x.property, le_rfl, zero_le_one⟩
  have hp : (⟨M.collar ((x : M.eCj → ℝ × V3), 0),
      M.d8f ⟨x.property, le_rfl, zero_le_one⟩⟩ : M.complex.space) =
      ⟨M.eCi x, SimplicialComplex.zV M.boundary_le
        (M.eCi x).property⟩ := Subtype.ext (M.cUP x)
  rw [hp] at h
  simpa only [zero_add] using h
end PoincareMT.aY.cc0
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem cc0.rn9
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (M : cc0 e R)
    {D S : Set (M.vertices → ℝ × V3)} (hD : c8 V2 D S)
    (hDK : D ⊆ M.complex.space) (cW : D ∩ M.boundary.space = S)
    (gamma : Q2 ≃ₜ S) (kN : gamma.f8)
    (r : V2 → X) (hrR : MapsTo r Q2 R)
    (ae5 : ∀ x : Q2, (gamma x : M.vertices → ℝ × V3) = M.coordinates (r x)) :
    ∃ j : V2 → X, e5 e j D2 ∧
      Topology.IsEmbedding (fun x : D2 => j x) ∧ MapsTo j D2 R ∧
      (∀ x : D2, j x ∈ frontier R ↔ (x : V2) ∈ Q2) ∧
      ∀ x ∈ Q2, j x = r x := by
  classical
  obtain ⟨b, hb, atC, fq⟩ :=
    arl.exists_extension hD gamma kN
  obtain ⟨f, hf, hfb⟩ := hb
  have hfK : MapsTo f D2 M.complex.space := by
    intro x hx
    rw [← hfb ⟨x, hx⟩]
    exact hDK (b ⟨x, hx⟩).property
  let j : V2 → X := fun x => M.inverse (f x)
  have aOM (x : D2) : j x = (M.homeomorph.symm ⟨(b x : M.vertices → ℝ × V3),
      hDK (b x).property⟩ : X) := by
    change (M.inverse (f x) : X) = _
    rw [← hfb x]
    exact M.inverse_eq ⟨(b x : M.vertices → ℝ × V3), hDK (b x).property⟩
  have m9S : Qg (fun x : D2 => j x) := by
    apply Continuous.congr _ (fun x => (aOM x).symm)
    exact continuous_subtype_val.comp (M.homeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp b.continuous).subtype_mk _))
  have eZc : Function.Injective (fun x : D2 => j x) := by
    intro x y hxy
    change j x = j y at hxy
    rw [aOM x, aOM y] at hxy
    have heq := M.homeomorph.symm.injective (Subtype.ext hxy)
    exact b.injective (Subtype.ext (congrArg
      (fun z : M.complex.space => (z : M.vertices → ℝ × V3)) heq))
  have hf' := hf
  obtain ⟨K, hK, hKs, _⟩ := hf'
  have bJ1 : e5 e j D2 := by
    have h := M.iOD.afH K hK
      (hKs.symm ▸ hf) (hKs.symm ▸ hfK)
    exact hKs ▸ h
  refine ⟨j, bJ1, (m9S.isClosedEmbedding eZc).isEmbedding,
    fun x _ => (M.inverse (f x)).property, ?_, ?_⟩
  · intro x
    rw [show j x = (M.inverse (f x) : X) from rfl, M.aBy _ (hfK x.property),
      ← hfb x]
    have hmem : (b x : M.vertices → ℝ × V3) ∈ M.boundary.space ↔
        (b x : M.vertices → ℝ × V3) ∈ S := by
      rw [← cW]
      exact ⟨fun h => ⟨(b x).property, h⟩, fun h => h.2⟩
    exact hmem.trans (fq x).symm
  · intro x hx
    have hv := congrArg Subtype.val (atC ⟨x, hx⟩)
    change (b ⟨x, sphere_subset_closedBall hx⟩ : M.vertices → ℝ × V3) =
      (gamma ⟨x, hx⟩ : M.vertices → ℝ × V3) at hv
    change (M.inverse (f x) : X) = r x
    rw [← hfb ⟨x, sphere_subset_closedBall hx⟩, hv, ae5 ⟨x, hx⟩]
    exact M.iOE _ (hrR hx)
end PoincareMT.aY
end
section
open Set Metric Geometry SignType
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
open Classical in
structure aoJ
    (e : ι → Qa X V3) (R : Set X) (j : V2 → X) where
  index : Finset R
  graph : X → (index → ℝ × V3)
  neighborhood : Set X
  ambient : SimplicialComplex ℝ (index → ℝ × V3)
  marked : Fin 4 → SimplicialComplex ℝ (index → ℝ × V3)
  model : neighborhood ≃ₜ ambient.space
  inverse : (index → ℝ × V3) → neighborhood
  parameter : (index → ℝ × V3) → V2
  rql : Qe neighborhood
  cWG : R ⊆ interior neighborhood
  b7Y : Qg graph
  ab1F : ∀ i,
    k7 (graph ∘ (e i).symm) (e i).target
  finite : ambient.faces.Finite
  arG : ∀ i, marked i ≤ ambient
  cWv : ∀ i t, t ∈ ambient.faces →
    (∀ v ∈ t, v ∈ (marked i).vertices) → t ∈ (marked i).faces
  ab1G : ambient.space = graph '' neighborhood
  dZX : (marked 0).space = graph '' R
  bh4 : (marked 1).space = graph '' frontier R
  beI : (marked 2).space = graph '' (j '' D)
  i0n : (marked 3).space = graph '' (j '' Q)
  gX7 : (marked 2).space ∩ (marked 1).space = (marked 3).space
  dFC : ∀ x : neighborhood, (model x : index → ℝ × V3) = graph x
  b6b : Qh inverse ambient.space
  inverse_eq : ∀ x : ambient.space, (inverse x : X) = (model.symm x : X)
  rqm :
    e5 e (fun x => (inverse x : X)) ambient.space
  bYV : ambient.n9 parameter
  gX6 : ∀ z : D, parameter (graph (j z)) = (z : V2)
  projections : ∀ x ∈ neighborhood,
    ∃ (i : ι) (V : Set X) (a : (index → ℝ × V3) →ᴬ[ℝ] V3),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ graph) (e i) V
  dKe : MapsTo j D R
  chart : D → Qa X C3
  weight : D → ℝ
  eDm : ∀ z : D, j z ∈ (chart z).source
  gOg : ∀ z : D, chart z (j z) = 0
  eDn : ∀ z i,
    k7 ((e i).symm.trans (chart z))
      ((e i).symm.trans (chart z)).source ∧
    k7 ((chart z).symm.trans (e i))
      ((chart z).symm.trans (e i)).source
  duS : ∀ z,
    ((chart z).source ⊆ interior R ∧
      ∀ x ∈ (chart z).source, x ∈ j '' D ↔ (chart z x).2 = 0) ∨
    ((∀ x ∈ (chart z).source, x ∈ R ↔ 0 ≤ (chart z x).1.1) ∧
      ∀ x ∈ (chart z).source, x ∈ j '' D ↔ 0 ≤ (chart z x).1.1 ∧ (chart z x).2 = 0)
  fyh : ∀ z, weight z ≠ 0
  overlap : ∀ i k (z : D), j z ∈ (chart i).source ∩ (chart k).source →
    ∃ V : Set R, IsOpen V ∧ (⟨j z, dKe z.property⟩ : R) ∈ V ∧
      MapsTo (Subtype.val : R → X) V ((chart i).source ∩ (chart k).source) ∧
      EqOn (fun y : R => sign (weight i * (chart i (y : X)).2))
        (fun y : R => sign (weight k * (chart k (y : X)).2)) V
  aS5 : (marked 2).vertices → D
  bKr : ∀ p : (marked 2).vertices,
    MapsTo (fun x => (inverse x : X)) (ambient.jZ p).space
      (chart (aS5 p)).source
  bBx : ∀ p : (marked 2).vertices,
    (ambient.jZ p).n9 (fun x => chart (aS5 p) (inverse x))
  star_injective : ∀ p : (marked 2).vertices,
    InjOn (fun x => chart (aS5 p) (inverse x)) (ambient.jZ p).space
  ab1H : ∀ p : (marked 2).vertices,
    ∃ O : Set X, IsOpen O ∧ (inverse p : X) ∈ O ∧
      O ⊆ (chart (aS5 p)).source ∧
      O ⊆ (fun x => (inverse x : X)) '' (ambient.jZ p).space
  dJG : ∀ p : (marked 2).vertices,
    chart (aS5 p) (inverse p) ∈
      interior ((fun x => chart (aS5 p) (inverse x)) '' (ambient.jZ p).space)
theorem ab1D [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (hR : Qe R) (he : j3 e R) {j : V2 → X}
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q) :
    Nonempty (aoJ e R j) := by
  classical
  obtain ⟨B, w, hB, adq⟩ :=
    ab1q he hj hemb hDR kZ
  obtain ⟨s, F, C, K, A, H, g, u, hC, hRC, hFc, akw, hK, hA,
    hKs, hA0, hA1, hA2, hA3, hAint, hHF, hgc, hg, abw, huf, hu, r8, ac6⟩ :=
    ab1I hR he hj hemb hDR kZ B
      (fun z => (hB z).1) (fun z i => ((hB z).2.2.1 i).1)
  choose z hsource n8 hinj bV1 hinterior using
    fun p : (A 2).vertices => ac6 p p.property
  exact ⟨{
    index := s
    graph := F
    neighborhood := C
    ambient := K
    marked := A
    model := H
    inverse := g
    parameter := u
    rql := hC
    cWG := hRC
    b7Y := hFc
    ab1F := akw
    finite := hK
    arG := fun i => (hA i).1
    cWv := fun i => (hA i).2.2
    ab1G := hKs
    dZX := hA0
    bh4 := hA1
    beI := hA2
    i0n := hA3
    gX7 := hAint
    dFC := hHF
    b6b := hgc
    inverse_eq := hg
    rqm := abw
    bYV := huf
    gX6 := hu
    projections := r8
    dKe := hDR
    chart := B
    weight := w
    eDm := fun z => (hB z).1
    gOg := fun z => (hB z).2.1
    eDn := fun z => (hB z).2.2.1
    duS := fun z => (hB z).2.2.2.1
    fyh := fun z => (hB z).2.2.2.2
    overlap := adq
    aS5 := z
    bKr := hsource
    bBx := n8
    star_injective := hinj
    ab1H := bV1
    dJG := hinterior }⟩
end PoincareMT.aY
end
section
open Set Metric Topology
namespace PoincareMT.aY
local notation "V1" => (Fin 1 → ℝ)
local notation "D1" => closedBall (0 : V1) 1
local notation "L0" => afV
local notation "L1" => afI (Fin 2)
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "H1" => abh (Fin 1) (Fin 2) L1
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "C1" => AddCircle (4 * (128 : ℝ))
noncomputable def m9v : C(C0 × C0, H0) :=
  ⟨fun z => ahg.symm (z, 0),
    ahg.symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
noncomputable def ab05 : C(H0, C0 × C0) :=
  ⟨fun x => (ahg x).1,
    continuous_fst.comp ahg.continuous⟩
theorem ab06 :
    Function.LeftInverse ab05 m9v := by
  intro z
  change (ahg
    (ahg.symm (z, 0))).1 = z
  rw [ahg.apply_symm_apply]
theorem ab07 (z : C0 × C0) :
    Function.Injective (FundamentalGroup.map m9v z) :=
  FundamentalGroup.dJ2 _ _
    ab06 z
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
noncomputable def aZi (phi : C(H, H)) : C(H, C) :=
  ⟨fun x => (aKy (phi x)).2,
    continuous_snd.comp (aKy.continuous.comp phi.continuous)⟩
theorem gcI (phi : C(H, H))
    (F : (ContinuousMap.id H).HomotopyRel phi B) (x : H) (hx : x ∈ B) :
    aZi phi x = (aKy x).2 := by
  have hfix : phi x = x := (F.apply_one x).symm.trans (F.eq_fst 1 hx)
  change (aKy (phi x)).2 = _
  rw [hfix]
theorem rnm (phi : C(H, H))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : closedBall (0 : V1) 1) (hb : ‖(b : V1)‖ = 1) (c : C) :
    ∃ x ∈ B, x.1 = b ∧ aZi phi x = c := by
  let x := aKy.symm ((b, 0), c)
  have hx : x ∈ B := ⟨hb, mem_univ _⟩
  refine ⟨x, hx, rfl, ?_⟩
  rw [gcI phi F x hx]
  exact congrArg Prod.snd (aKy.apply_symm_apply ((b, 0), c))
theorem abUv
    {α β : Type*} (e : α → Qa X V3)
    (d : β → Qa X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (x : R) :
    ∃ (i : α) (K : SimplicialComplex ℝ V3) (V : Set R) (w : V3 → ℝ),
      K.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧
      MapsTo (Subtype.val : R → X) V (e i).source ∧
      ((e i) ∘ (Subtype.val : R → X)) '' V ⊆ K.space ∧
      K.space ⊆ (e i).target ∧ MapsTo (e i).symm K.space R ∧
      K.n9 w ∧
      ∀ (z : V3) (_hz : z ∈ K.space) (hy : (e i).symm z ∈ R),
        aZi phi (aoO (Fin 1) (Fin 2) L
          ⟨(e i).symm z, hy⟩) = (w z : C) := by
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, hKR, hf, oA⟩ :=
    jw.coordinates x (mem_univ x)
  obtain ⟨a, ha⟩ := hd.cMT j
  let ell : V3 →ᴬ[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (1 : Fin 2) : V2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ V1 V2)).toContinuousAffineMap.comp
        a.toContinuousAffineMap
  obtain ⟨J, hJ, hJK, hw⟩ := hf.postcomp ell
  refine ⟨i, J, V, ell ∘ f, hJ, hV, hxV, hVi, ?_, ?_, ?_, hw, ?_⟩
  · exact hVK.trans hJK.symm.subset
  · exact hJK.subset.trans hKt
  · intro z hz
    obtain ⟨y, _, hy⟩ := hKR (hJK.subset hz)
    exact hy ▸ y.property
  · intro z hz hy
    let y : R := ⟨(e i).symm z, hy⟩
    have hzt := hKt (hJK.subset hz)
    have hiy : e i (y : X) = z := (e i).right_inv hzt
    obtain ⟨hys, heq⟩ := oA y ((e i).map_target hzt)
      (by rw [hiy]; exact hJK.subset hz)
    rw [hiy] at heq
    have hft : f z ∈ (d j).target := heq.symm ▸ (d j).map_source hys
    have adD : (acD (Fin 1) (Fin 2) L phi y : X) =
        ((a (f z)).1, QuotientAddGroup.mk (a (f z)).2) := by
      calc
        (acD (Fin 1) (Fin 2) L phi y : X) =
            (d j).symm (d j (acD (Fin 1) (Fin 2) L phi y)) :=
          ((d j).left_inv hys).symm
        _ = (d j).symm (f z) := congrArg (d j).symm heq.symm
        _ = ((a (f z)).1, QuotientAddGroup.mk (a (f z)).2) := ha (f z) hft
    change aHc (Fin 2)
      (acD (Fin 1) (Fin 2) L phi y : X).2 1 = (ell (f z) : C)
    rw [adD]
    rfl
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "V1" => (Fin 1 → ℝ)
local notation "D" => closedBall (0 : V1) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
noncomputable def roY (b : D) :
    ContinuousMap.HomotopyEquiv (D × C) C := by
  let q : C(D × C, C) := ⟨Prod.snd, continuous_snd⟩
  let s : C(C, D × C) := ⟨fun z => (b, z), continuous_const.prodMk continuous_id⟩
  let G : (s.comp q).Homotopy (ContinuousMap.id (D × C)) :=
    { toFun := fun z =>
        (⟨(1 - (z.1 : ℝ)) • (b : V1) + (z.1 : ℝ) • (z.2.1 : V1),
          (convex_closedBall (0 : V1) 1) b.property z.2.1.property
            (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 _)⟩,
          z.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := by
        intro x
        apply Prod.ext
        · apply Subtype.ext
          simp [s, q]
        · rfl
      map_one_left := by
        intro x
        apply Prod.ext
        · apply Subtype.ext
          simp
        · rfl }
  exact
    { toFun := q
      invFun := s
      left_inv := ⟨G⟩
      right_inv := by
        have h : q.comp s = ContinuousMap.id C := by ext x; rfl
        rw [h] }
theorem abYf (x : D × C) :
    Function.Bijective (FundamentalGroup.map
      (⟨Prod.snd, continuous_snd⟩ : C(D × C, C)) x) :=
  FundamentalGroup.dgG
    (roY x.1) x
theorem abUM (b : D) (c : C) :
    Function.Bijective (FundamentalGroup.map
      (⟨fun z : C => (b, z), continuous_const.prodMk continuous_id⟩ : C(C, D × C)) c) :=
  FundamentalGroup.dgG
    (roY b).symm c
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem acgS :
    IsPreconnected {x : D | ‖(x : V2)‖ = 1} := by
  have hdim : 1 < Module.finrank ℝ V2 := by simp
  have hrank : 1 < Module.rank ℝ V2 := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  have himage : (Subtype.val : D → V2) '' {x : D | ‖(x : V2)‖ = 1} =
      sphere (0 : V2) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr hy
    · intro hx
      exact ⟨⟨x, sphere_subset_closedBall hx⟩, mem_sphere_zero_iff_norm.mp hx, rfl⟩
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [himage]
  exact (isConnected_sphere hrank 0 zero_le_one).isPreconnected
theorem acgT
    (f : C(H, H)) (hfix : ∀ x ∈ B, f x = x) :
    Nonempty ((ContinuousMap.id H).HomotopyRel f B) := by
  let A : Set D := {x : D | ‖(x : V2)‖ = 1}
  let b : D := ⟨fun _ => 1, by simp⟩
  have hb : b ∈ A := by
    change ‖fun _ : Fin 2 => (1 : ℝ)‖ = 1
    simp
  let P : H ≃ₜ (D × Qf p) :=
    (Homeomorph.refl D).prodCongr a4X
  let f' : C(D × Qf p, D × Qf p) :=
    (⟨P, P.continuous⟩ : C(H, D × Qf p)).comp
      (f.comp (⟨P.symm, P.symm.continuous⟩ : C(D × Qf p, H)))
  have hf' (x : D) (hx : x ∈ A) (z : Qf p) : f' (x, z) = (x, z) := by
    have hxB : P.symm (x, z) ∈ B := ⟨hx, mem_univ _⟩
    change P (f (P.symm (x, z))) = (x, z)
    rw [hfix _ hxB, P.apply_symm_apply]
  obtain ⟨G⟩ := (convex_closedBall (0 : V2) 1).acgU
    acgS b hb p f' hf'
  refine ⟨{
    toFun := fun z => P.symm (G (z.1, P z.2))
    continuous_toFun := P.symm.continuous.comp
      (G.continuous.comp (continuous_fst.prodMk (P.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro x
    rw [G.apply_zero]
    exact P.symm_apply_apply x
  · intro x
    rw [G.apply_one]
    change P.symm (P (f (P.symm (P x)))) = f x
    rw [P.symm_apply_apply, P.symm_apply_apply]
  · intro t x hx
    have hxA : P x ∈ A ×ˢ univ := ⟨hx.1, mem_univ _⟩
    change P.symm (G (t, P x)) = x
    rw [G.eq_fst t hxA]
    exact P.symm_apply_apply x
theorem ab0E
    (phi g : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (hg : ∀ x ∈ B, g x = x) :
    Nonempty (phi.HomotopyRel g B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel g B) := by
  obtain ⟨G⟩ := acgT g hg
  exact ⟨⟨F.symm.trans G⟩, ⟨G⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem rwO
    {X : Type*} [Qb X] (p : ℝ) [Fact (0 < p)]
    (q : C(X, Qf p)) (hq : Function.Surjective q)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p) :
    (interior (q ⁻¹' AddCircle.nV p a b)).Nonempty := by
  let A := AddCircle.nV p a b
  have hmid : (((a + b) / 2 : ℝ) : Qf p) ∈ interior A := by
    rw [AddCircle.m95 p ha hb]
    exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨x, hx⟩ := hq (((a + b) / 2 : ℝ) : Qf p)
  have hopen : IsOpen (q ⁻¹' interior A) := isOpen_interior.preimage q.continuous
  have hsub : q ⁻¹' interior A ⊆ interior (q ⁻¹' A) :=
    hopen.subset_interior_iff.mpr (preimage_mono interior_subset)
  exact ⟨x, hsub (by change q x ∈ interior A; rw [hx]; exact hmid)⟩
theorem rwP
    {X : Type*} [Qb X] (p : ℝ) [Fact (0 < p)]
    (q : C(X, Qf p)) (hq : Function.Surjective q)
    {a b : ℝ} (ha : 0 < a) (hb : b < p) :
    (interior (interior (q ⁻¹' AddCircle.nV p a b))ᶜ).Nonempty := by
  let R := q ⁻¹' AddCircle.nV p a b
  have hR : IsClosed R :=
    (AddCircle.br5 p a b).isClosed.preimage q.continuous
  obtain ⟨x, hx⟩ := hq 0
  have hxR : x ∈ Rᶜ := by
    intro h
    have hzero : (0 : Qf p) ∈ AddCircle.nV p a b := by
      change q x ∈ AddCircle.nV p a b at h
      rwa [hx] at h
    exact AddCircle.ko2 p ha hb hzero
  have hsub : Rᶜ ⊆ interior (interior R)ᶜ :=
    hR.isOpen_compl.subset_interior_iff.mpr (compl_subset_compl.mpr interior_subset)
  exact ⟨x, hsub hxR⟩
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
local notation "O" => (Set.ofPred (fun x : P2 ↦ x ∈ m9 8 1 ∧ depth 8 x = -1))
theorem acza
    {X : Type*} [Qb X] {R : Set X}
    {T Q S : Set P2} (hT : c8 P2 T Q) (hQS : Q ⊆ S)
    (c : Bool → P2 → P2) (hc : ∀ i, Qh (c i) source)
    (hQ : ∀ i z, z ∈ source → (c i z ∈ Q ↔ z.1 = 0))
    (E : Fin 2 → Set P2) (hEdis : Disjoint (E 0) (E 1))
    (hcover : (c false '' source ∪ c true '' source) ∪ (E 0 ∪ E 1) = S)
    (positive : Bool → Bool)
    (H : ∀ j, Sq ≃ₜ E j) (hH : ∀ j, (H j).f8)
    (hHQ : ∀ j (z : Sq), (H j z : P2) ∈ Q ↔ (z : P2).2 = 0)
    (kS : ∀ j i, E j ∩ (c i '' source) =
      c i '' arm (adl (if j = 0 then positive i else !(positive i))))
    (hleft : ∀ j (t : I), (H j ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (if j = 0 then positive false else !(positive false))))
    (hright : ∀ j (t : I), (H j ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (if j = 0 then positive true else !(positive true))))
    (old : P2 → X) (hold : Qh old Q) (gey : MapsTo old Q R)
    (rim : C(Q, R)) (lW : ∀ z : Q, (rim z : X) = old z)
    (hnon : ¬ rim.Nullhomotopic)
    (τ : C3 → X) (hτ : Qh τ iG) (hτR : MapsTo τ iG R)
    (h0 : ∀ p ∈ source, old (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, old (c true p) = τ ((p.2, -p.2), p.1))
    (f : Fin 2 → Fin 2 → P2 → X) (g : Fin 2 → P2 → X)
    (C : ∀ j, bjV (f j) (g j))
    (hf0 : ∀ j (z : Sq), f j 0 z = old (H j z))
    (hf1 : ∀ j (t : I), f j 1 (t, 0) = τ
      (aBL (!(if j = 0 then positive false else !(positive false)))
        (!(if j = 0 then positive true else !(positive true))) (bZc true (t, 0))))
    (hg : ∀ j, Qh (g j) (m9 8 1))
    (hgR : ∀ j, MapsTo (g j) (m9 8 1) R) :
    ∃ (j : Fin 2) (fyO : C(O, R)),
      (∀ z : O, (fyO z : X) = g j z) ∧ ¬ fyO.Nullhomotopic := by
  obtain ⟨A, hA⟩ := rB0 c positive (H 0) (hHQ 0)
    (hleft 0) (hright 0) old hold gey τ hτ hτR h0 h1
  obtain ⟨B, hB⟩ := rB0 c (fun i ↦ !(positive i))
    (H 1) (hHQ 1) (hleft 1) (hright 1) old hold gey τ hτ hτR h0 h1
  have c1Q := aczC hT hQS c hc hQ hEdis hcover
    positive (kS 0) (H 0) (hH 0) (hHQ 0) (hleft 0) (hright 0)
    (H 1) (hHQ 1) (hleft 1) (hright 1) old hold gey rim lW hnon
      τ hτ hτR h0 h1 A B hA hB
  rcases aczA τ hτ hτR positive A B c1Q with m8g | m8h
  · obtain ⟨fyO, hval, hnon⟩ := (C 0).rB1 (hg 0) (hgR 0)
      A ((gZt positive).map (bZd τ hτ hτR).continuous)
      (fun t ↦ (hA t).trans (hf0 0 ⟨(t, 0), t.property, by norm_num⟩).symm)
      (fun t ↦ (hf1 0 t).symm) m8g
    exact ⟨0, fyO, hval, hnon⟩
  · obtain ⟨fyO, hval, hnon⟩ := (C 1).rB1 (hg 1) (hgR 1)
      B ((gZt (fun i ↦ !(positive i))).map
        (bZd τ hτ hτR).continuous)
      (fun t ↦ (hB t).trans (hf0 1 ⟨(t, 0), t.property, by norm_num⟩).symm)
      (fun t ↦ (hf1 1 t).symm) m8h
    exact ⟨1, fyO, hval, hnon⟩
end PoincareMT.aY.dO
end
section
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.cqc
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "Ann" => m9 8 1
local notation "Index" => (cXb ⊕ Bool)
variable {SA SM SC D : Set P2} {pA pL pR pC : I01 → P2}
  {s : bBA SA SM SC pA pL pR pC}
  {H : bVn s D} (N : cqc H)
def aUK (_N : cqc H) : Set P2 :=
  ((SA \ interior D) ∪ (SM \ interior D)) ∪ (SC \ interior D)
def cM8 (i : Index) (x : H.aqs i) : P2 := N.copy i x
noncomputable def bRs (hAM : Disjoint SA SM) (hAC : Disjoint SA SC)
    (hMC : Disjoint SM SC) : N.aUK → P2 :=
  bBt
    (disjoint_union_left.mpr ⟨hAC.mono sdiff_subset sdiff_subset,
      hMC.mono sdiff_subset sdiff_subset⟩)
    (bBt (hAM.mono sdiff_subset sdiff_subset)
      (N.cM8 (.inl .first)) (N.cM8 (.inl .middle)))
    (N.cM8 (.inl .last))
theorem i2O (i : Index) : IsEmbedding (N.cM8 i) :=
  IsEmbedding.subtypeVal.comp (N.rCd i)
theorem ngu {i j : cXb} (hij : i ≠ j) :
    Disjoint (range (N.cM8 (.inl i))) (range (N.cM8 (.inl j))) := by
  apply disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have h := (N.rCr _ _ _ _).mp (Subtype.ext hy.symm)
  exact s.ngs hij ⟨x, x.property.1⟩ ⟨y, y.property.1⟩ h
theorem i2Q (hAM : Disjoint SA SM) (hAC : Disjoint SA SC)
    (hMC : Disjoint SM SC) : Function.Injective (N.bRs hAM hAC hMC) := by
  apply dYP
  · exact dYP _ (N.i2O _).injective
      (N.i2O _).injective (N.ngu (by decide))
  · exact (N.i2O _).injective
  · erw [c5d]
    exact disjoint_union_left.mpr ⟨N.ngu (by decide),
      N.ngu (by decide)⟩
theorem acAE (hAM : Disjoint SA SM) (hAC : Disjoint SA SC)
    (hMC : Disjoint SM SC) : range (N.bRs hAM hAC hMC) =
    (range (N.cM8 (.inl .first)) ∪ range (N.cM8 (.inl .middle))) ∪
      range (N.cM8 (.inl .last)) := by
  unfold bRs
  erw [c5d, c5d]
  rfl
theorem ksT (hAM : Disjoint SA SM) (hAC : Disjoint SA SC)
    (hMC : Disjoint SM SC) :
    range (N.bRs hAM hAC hMC) ∪
      (range (N.cM8 (.inr false)) ∪ range (N.cM8 (.inr true))) = Ann := by
  rw [N.acAE]
  ext z
  constructor
  · rintro (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | (⟨x, rfl⟩ | ⟨x, rfl⟩)) <;>
      exact (N.copy _ x).property
  · intro hz
    obtain ⟨i, x, hx⟩ := mem_iUnion.mp (N.gZw.symm.subset (mem_univ (⟨z, hz⟩ : Ann)))
    have hv : N.cM8 i x = z := congrArg Subtype.val hx
    cases i with
    | inl i =>
      cases i with
      | first => exact Or.inl (Or.inl (Or.inl ⟨x, hv⟩))
      | middle => exact Or.inl (Or.inl (Or.inr ⟨x, hv⟩))
      | last => exact Or.inl (Or.inr ⟨x, hv⟩)
    | inr b =>
      cases b with
      | false => exact Or.inr (Or.inl ⟨x, hv⟩)
      | true => exact Or.inr (Or.inr ⟨x, hv⟩)
theorem ksS {X : Type*} {f g : P2 → X} {τ : (P2 × ℝ) → X}
    (hAM : Disjoint SA SM) (hAC : Disjoint SA SC) (hMC : Disjoint SM SC)
    (aas : ∀ i (x : H.aqs i), g (N.copy i x) = bVn.bgv f τ i x)
    (x : N.aUK) : g (N.bRs hAM hAC hMC x) = f x :=
  dYQ _ (fun y => dYQ _
    (aas (.inl .first)) (aas (.inl .middle)) y) (aas (.inl .last)) x
theorem ngk
    (hAM : Disjoint SA SM) (hAC : Disjoint SA SC) (hMC : Disjoint SM SC)
    (hS : ∀ i, c8 P2 (s.aUK i) (frontier (s.aUK i)))
    (hD : c8 P2 D (frontier D)) :
    ∃ j : P2 → P2, fF j N.aUK ∧
      ∀ x : N.aUK, j x = N.bRs hAM hAC hMC x := by
  have hrep (i : Index) : ∃ j : P2 → P2, fF j (H.aqs i) ∧
      ∀ x : H.aqs i, j x = N.cM8 i x := by
    obtain ⟨j, hj, hjv⟩ := N.acAB hS hD i
    exact ⟨j, hj, fun x => (hjv x).symm⟩
  exact dY5 _ _ _
    (dY5 _ _ _ (hrep (.inl .first))
      (hrep (.inl .middle))) (hrep (.inl .last))
end PoincareMT.aY.dO.cqc
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval wZ
namespace Geometry.aaU.bbC
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Rim" => Set.ofPred (fun z : P2 => depth 8 z = -1 ∨ depth 8 z = 1)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
  {step : Step s t} {j : P2 → t.Carrier} {R wS : Set M}
  {a b : Ann} {W : Set s.Carrier} {ε : ℝ}
  (A : bbC step j R wS a b W ε)
theorem ksF : A.support.space ⊆ (A.window.right.trans A.chart).target := by
  intro z hz
  have hzQ := A.aTZ hz
  exact ⟨hzQ, A.window.bG6.symm.subset
    (A.bc4 (A.chart.map_target hzQ)).2⟩
theorem rBJ (u : I) (x : t.Carrier) :
    A.ambient u x ∈ (A.window.right.trans A.chart).source ↔
      x ∈ (A.window.right.trans A.chart).source := by
  let T := A.window.right.trans A.chart
  have hout (y : t.Carrier) (hy : y ∉ T.source) : A.ambient u y = y := by
    apply A.outside u
    rintro ⟨z, hz, rfl⟩
    exact hy (T.map_target (A.ksF hz))
  constructor
  · intro hx
    by_contra hn
    exact hn (hout x hn ▸ hx)
  · intro hx
    by_contra hn
    have hfix := hout (A.ambient u x) hn
    have heq : A.ambient u x = x := (A.ambient u).injective hfix
    exact hn (heq.symm ▸ hx)
theorem rBK (u : I) (x : t.Carrier)
    (hx : x ∈ (A.window.right.trans A.chart).source) :
    (A.window.right.trans A.chart) (A.ambient u x) =
      A.motion.map u ((A.window.right.trans A.chart) x) := by
  let T := A.window.right.trans A.chart
  rw [A.formula u hx]
  change T (T.symm (A.motion.map u (T x))) = A.motion.map u (T x)
  apply T.right_inv
  by_cases hz : T x ∈ A.support.space
  · exact A.ksF
      ((A.motion.carrier u).subset (mem_image_of_mem (A.motion.map u) hz))
  · rw [A.motion.outside u (T x) (fun h => hz (interior_subset h))]
    exact T.map_source hx
theorem rBL (u : I) (D : Set P2) :
    (A.window.right.trans A.chart) ''
        (((A.ambient u) ∘ j) '' D ∩ (A.window.right.trans A.chart).source) ∩
      A.support.space =
    A.motion.map u '' ((A.window.right.trans A.chart) ''
      (j '' D ∩ (A.window.right.trans A.chart).source) ∩ A.support.space) := by
  let T := A.window.right.trans A.chart
  have duz (z : V3) : A.motion.map u z ∈ A.support.space ↔ z ∈ A.support.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (A.motion.carrier u).symm.subset hz
      exact (A.motion.map u).injective heq ▸ hy
    · intro hz
      exact (A.motion.carrier u).subset (mem_image_of_mem (A.motion.map u) hz)
  apply Subset.antisymm
  · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyT⟩, hyz⟩, hzJ⟩
    have hxy' : A.ambient u (j x) = y := hxy
    have hxT : j x ∈ T.source :=
      (A.rBJ u _).mp (hxy'.symm ▸ hyT)
    have heq : A.motion.map u (T (j x)) = z :=
      (A.rBK u _ hxT).symm.trans ((congrArg T hxy).trans hyz)
    exact ⟨T (j x), ⟨⟨j x, ⟨mem_image_of_mem j hx, hxT⟩, rfl⟩,
      (duz _).mp (heq.symm ▸ hzJ)⟩, heq⟩
  · rintro z ⟨y, ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvT⟩, hvy⟩, hyJ⟩, rfl⟩
    have hxT : j x ∈ T.source := hxv.symm ▸ hvT
    have hxy : T (j x) = y := (congrArg T hxv).trans hvy
    refine ⟨⟨A.ambient u (j x), ⟨⟨x, hx, rfl⟩,
      (A.rBJ u _).mpr hxT⟩, ?_⟩, (duz _).mpr hyJ⟩
    rw [A.rBK u _ hxT, hxy]
theorem e2Z (u : I) :
    (A.window.right.trans A.chart) ''
        (((A.ambient u) ∘ j) '' Ann ∩ (A.window.right.trans A.chart).source) ∩
      A.support.space = A.motion.map u '' A.source.space := by
  rw [A.rBL, A.ayU]
theorem bM0 (u : I) :
    (A.window.right.trans A.chart) ''
        (((A.ambient u) ∘ j) '' Rim ∩ (A.window.right.trans A.chart).source) ∩
      A.support.space = A.motion.map u '' A.boundary.space := by
  rw [A.rBL, A.bh4]
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acw1
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {face : Finset V} (gZl : face ∈ K.faces)
    (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (boundary : Bool) (a3C : Set V)
    (zW : (boundary = true → K₁.space ⊆ a3C) ∧
      (boundary = false → a3C ⊆ K₀.space))
    {R wS W : Set M} (hF : wS = frontier R ∩ W)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ a3C)
    (Q : Qa t.Carrier E)
    (B : Qa s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz E)
    (htarget : Q.target = B.target)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (hmark : boundary = true → Q.source ⊆ t.projection ⁻¹' W)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target)
    (n8 : ∀ x ∈ convexHull ℝ (face : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (oq : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ a, IsOpen (U a))
    (alI : ∀ a : K.faces, MapsTo j (convexHull ℝ (a.val : Set V)) (U a)) :
    Nonempty (bjO step K K₀ K₁ j Q B J U R wS boundary) := by
  cases boundary with
  | false =>
    obtain ⟨cjx, P, P₀, L, ε, gZm, ksD, gZn, aaD, hε,
      hP, hP₀, hPs, a55, aGq, hPJ, cW, hL,
      R₀, T, T₀, hR₀, dtQ, hT, hTs, hT₀, cK7, kL,
      H, a18, bUh, bUM,
      G, hG, apS, hzero, oA, hout, hprefix, bpx, wD,
      anu, eib, aas⟩ :=
      step.acxg K K₀ K₁ hK hK₀ hK₁ gZl hsource
        (zW.2 rfl) (hF.subset.trans inter_subset_left) hj hjR kZ Q B hQ hB
        htarget hval hmaps J hJ hcv hJQ n8 oq U hU alI
    obtain ⟨V, hV, hVs⟩ := bUh
    exact ⟨{
      support := cjx
      source := P
      bQZ := P₀
      targets := L
      plane := ⊤
      duA := gZm
      fv0 := ksD
      support_subset := gZn
      cVO := gZn.trans hJQ
      gac := (gZn.trans hJQ).trans htarget.subset
      a9B := hP
      f9N := hP₀
      ayU := hPs
      ci5 := a55
      rBw := aGq
      ayI := hPJ
      ehh := by
        intro x hx ajL
        rcases hsource.subset hx with nfW | aGG
        · exact False.elim (ajL nfW)
        · exact aaD x aGG ajL
      rBx := cW
      cMA := fun a => (hL a).1
      e3b := fun a => (hL a).2.1
      eDw := fun a => (hL a).2.2
      subdivision := R₀
      aJV := T
      aH3 := T₀
      duy := hR₀
      fvV := dtQ
      cw6 := hT
      dux := hTs
      cw5 := hT₀
      bU8 := cK7
      eDy := kL
      epsilon := ε
      epsilon_pos := hε
      coordinates := H
      bQ6 := a18
      fvW := V
      kj7 := hV
      kj8 := hVs
      position := bUM
      rBy := fun h => Bool.noConfusion h
      nfX := fun h => Bool.noConfusion h
      gVV := fun _ => rfl
      ambient := G
      kkm := hG
      bp3 := apS
      zero := hzero
      dgU := oA
      exterior := hout
      gVa := hprefix
      region := fun a => (wD a).1
      mark := fun a => (wD a).2
      eid := fun _ => bpx
      bnz := anu
      rBz := eib
      retained := aas }⟩
  | true =>
    obtain ⟨ell, A, P, P₀, L, ε, hell, hAs, ksC, hε,
      hP, hP₀, hPs, a55, aGq, hPJ, cW, hPA, hL,
      R₀, T, T₀, hR₀, dtQ, hT, hTs, hT₀, cK7, kL,
      H, a18, ju, bUh, bUM,
      G, hG, apS, hzero, oA, hout, hprefix, wD,
      anu, eib, aas⟩ :=
      step.acxc K K₀ K₁ hK hK₀ hK₁ gZl hsource
        hF hj (fun x hx ↦ (kZ x (SimplicialComplex.zV hK₁ hx)).mpr
          (zW.1 rfl hx)) Q B hQ hB htarget hval hmaps (hmark rfl)
        J hJ hcv hJQ n8 oq U hU alI
    obtain ⟨V, hV, hVs⟩ := bUh
    exact ⟨{
      support := J
      source := P
      bQZ := P₀
      targets := L
      plane := A
      duA := hJ
      fv0 := hcv
      support_subset := Subset.rfl
      cVO := hJQ
      gac := hJQ.trans htarget.subset
      a9B := hP
      f9N := hP₀
      ayU := hPs
      ci5 := a55
      rBw := aGq
      ayI := hPJ
      ehh := by
        intro x hx ajL
        rcases hsource.subset hx with nfW | aGG
        · exact False.elim (ajL nfW)
        · exact (n8 x aGG).2
      rBx := cW
      cMA := fun a => (hL a).1
      e3b := fun a => (hL a).2.1
      eDw := fun a => (hL a).2.2.1
      subdivision := R₀
      aJV := T
      aH3 := T₀
      duy := hR₀
      fvV := dtQ
      cw6 := hT
      dux := hTs
      cw5 := hT₀
      bU8 := cK7
      eDy := kL
      epsilon := ε
      epsilon_pos := hε
      coordinates := H
      bQ6 := a18
      fvW := V
      kj7 := hV
      kj8 := hVs
      position := bUM
      rBy := fun _ => rfl
      nfX := fun _ =>
        ⟨ell, hell, hAs, ksC, hPA, fun a => (hL a).2.2.2, ju⟩
      gVV := fun h => Bool.noConfusion h
      ambient := G
      kkm := hG
      bp3 := apS
      zero := hzero
      dgU := oA
      exterior := hout
      gVa := hprefix
      region := fun a => (wD a).1
      mark := fun a => (wD a).2.2
      eid := fun h => Bool.noConfusion h
      bnz := anu
      rBz := eib
      retained := aas }⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
structure eka {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {aqs a3C : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    (old : aH5 e f aqs a3C R) (i : old.Index) where
  gam : old.mate i ≠ i
  source : Fin 3 → SimplicialComplex ℝ E
  a9B : ∀ j, (source j).faces.Finite
  ayI : ∀ j, (source j).space ⊆ aqs
  dY8 : ∀ j, e5 e f (source j).space
  dJx : (source 2).space = old.pieces i
  eC7 : old.pieces i ⊆ (source 0).space
  eC8 : old.pieces (old.mate i) ⊆ (source 1).space
  disjoint : Disjoint (source 0).space (source 1).space
  brY : IsEmbedding (fun x : (source 0).space ↦ f x)
  brZ : IsEmbedding (fun x : (source 1).space ↦ f x)
  bEg : Set aqs
  bEh : Set aqs
  kkx : IsOpen bEg
  kky : IsOpen bEh
  kkz : (Subtype.val : aqs → E) ⁻¹' old.pieces i ⊆ bEg
  kkA : (Subtype.val : aqs → E) ⁻¹' old.pieces (old.mate i) ⊆ bEh
  kkB : Subtype.val '' bEg ⊆ (source 0).space
  kkC : Subtype.val '' bEh ⊆ (source 1).space
  target : Set X
  dFM : IsOpen target
  kkD : f '' old.pieces i ⊆ target
  b3s : ∀ x ∈ aqs, f x ∈ target → x ∈ (source 0).space ∪ (source 1).space
  intersection : target ∩ (f '' (source 0).space ∩ f '' (source 1).space) = f '' old.pieces i
  charts : f '' old.pieces i → Qa X V3
  eDm : ∀ y, (y : X) ∈ (charts y).source
  eWK : ∀ y, (charts y).source ⊆ target
  eDn : ∀ y k, (e k).symm.trans (charts y) ∈ jz V3
  gan : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' (source 0).space ↔ charts y z 0 = 0 ∧ z ∈ R)
  gao : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' (source 1).space ↔ charts y z 1 = 0 ∧ z ∈ R)
  dJb : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' old.pieces i ↔ z ∈ R ∧ charts y z 0 = 0 ∧ charts y z 1 = 0)
  gaq : ∀ y, (charts y).source ⊆ interior R ∨
    ((∀ z ∈ (charts y).source, z ∈ R ↔ 0 ≤ charts y z 2) ∧
      ∀ z ∈ (charts y).source, z ∈ frontier R ↔ charts y z 2 = 0)
  sample : Finset (f '' old.pieces i)
  graph : X → (sample → ℝ × V3)
  core : Set X
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  marks : Sum Bool (Fin 3) → SimplicialComplex ℝ (sample → ℝ × V3)
  homeomorph : core ≃ₜ complex.space
  inverse : (sample → ℝ × V3) → core
  clips : Fin 3 → SimplicialComplex ℝ E
  b6I : Qe core
  bEi : f '' old.pieces i ⊆ interior core
  bem : core ⊆ target
  b7Y : Qg graph
  dYd : ∀ k, k7 (graph ∘ (e k).symm) (e k).target
  bgq : ∀ x ∈ core, ∀ y : X, graph x = graph y → x = y
  aJU : complex.faces.Finite
  bh6 : ∀ j, marks j ≤ complex ∧ (marks j).faces.Finite ∧
    ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ (marks j).vertices) → t ∈ (marks j).faces
  iUZ : complex.space = graph '' core
  duF : (marks (.inl false)).space = graph '' (core ∩ R)
  dJy : (marks (.inl true)).space = graph '' (core ∩ frontier R)
  cWk : ∀ j, (marks (.inr j)).space = graph '' (core ∩ (f '' (source j).space))
  bbw : ∀ j, (clips j).faces.Finite ∧
    (clips j).space = (source j).space ∩ f ⁻¹' core ∧
    fF (graph ∘ f) (clips j).space ∧
    (graph ∘ f) '' (clips j).space = (marks (.inr j)).space
  bnB : ∀ x : core, (homeomorph x : sample → ℝ × V3) = graph x
  b6b : Qh inverse complex.space
  aU4 : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  bbs : e5 e (fun z ↦ (inverse z : X)) complex.space
  kkE : ∀ x ∈ core, ∃ (k : ι) (V : Set X)
    (a : (sample → ℝ × V3) →ᴬ[ℝ] V3),
    IsOpen V ∧ x ∈ V ∧ V ⊆ (e k).source ∧ EqOn (a ∘ graph) (e k) V
  dJc : ∀ p ∈ (marks (.inr 2)).vertices,
    ∃ y : f '' old.pieces i,
      MapsTo (fun z ↦ (inverse z : X)) (complex.jZ p).space (charts y).source ∧
      (complex.jZ p).n9 (charts y ∘ (fun z ↦ (inverse z : X)))
theorem aH5.mZw
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {aqs a3C : Set E} [T2Space X]
    {e : ι → Qa X V3} {f : E → X} {R : Set X}
    (old : aH5 e f aqs a3C R) (hf : e5 e f aqs)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ a3C)) :
    Nonempty (eka old i) := by
  classical
  have hne := (old.interval i hball).1
  obtain ⟨P, Q, U, V, O, B, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
      hO, hAO, kL, hinter, hB⟩ := old.kkw hf i hne
  have htri : ∃ S : SimplicialComplex ℝ E, S.faces.Finite ∧ S.space = old.pieces i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨S, hS, hSs, _⟩, _⟩, _⟩ := hball
    exact ⟨S, hS, hSs⟩
  obtain ⟨S, hS, hSs⟩ := htri
  let source : Fin 3 → SimplicialComplex ℝ E := ![P, Q, S]
  have hsource : ∀ j, (source j).faces.Finite := by
    intro j
    fin_cases j <;> assumption
  have hSD : S.space ⊆ aqs := fun x hx ↦ (old.aDw i (hSs ▸ hx)).1
  have cGA : ∀ j, (source j).space ⊆ aqs := by
    intro j
    fin_cases j <;> assumption
  have iUX := hf.restrict_finite S hS hSD
  have duo : ∀ j, e5 e f (source j).space := by
    intro j
    fin_cases j <;> assumption
  have hAc : Qe (f '' old.pieces i) :=
    (old.compact i).image_of_continuousOn
      (hf.continuousOn.mono (fun x hx ↦ (old.aDw i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, akw, hsep, hK0,
      hJ, aGr, hJR, hJF, bQh, hT, hH0, hgc, hg, abw, r8⟩ :=
    iTf he hAc hAn hO hAO (fun _ : Fin 3 ↦ E)
      source hsource (fun _ ↦ f) duo
  have htrace (Z : Set X) :
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, ⟨(g z).property, hgz⟩, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK : F x ∈ K0.space := aGr.symm ▸ mem_image_of_mem F hx.1
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hx.1⟩)
      change (g (F x) : X) ∈ Z
      rw [hv]
      exact hx.2
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJa : (J (.inr 2)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [bQh, htrace]
    change F '' (C ∩ (f '' S.space)) = _
    rw [hSs]
  have hJK (j : Sum Bool (Fin 3)) : (J j).space ⊆ K0.space := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hz
    exact K0.convexHull_subset_space ((hJ j).1 ht) hzt
  obtain ⟨K, L, hK, asp, hL, ac6⟩ := f5W
    e he.compatible he.cover K0 hK0 abw hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr 2) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr asp.aaN.symm)
  refine ⟨{
    gam := hne
    source := source
    a9B := hsource
    ayI := cGA
    dY8 := duo
    dJx := hSs
    eC7 := hiP
    eC8 := hmQ
    disjoint := hPQ
    brY := hPi
    brZ := hQi
    bEg := U
    bEh := V
    kkx := hU
    kky := hV
    kkz := hiU
    kkA := hmV
    kkB := hUP
    kkC := hVQ
    target := O
    dFM := hO
    kkD := hAO
    b3s := kL
    intersection := hinter
    charts := B
    eDm := fun y ↦ (hB y).1
    eWK := fun y ↦ (hB y).2.1
    eDn := fun y ↦ (hB y).2.2.1
    gan := fun y ↦ (hB y).2.2.2.1
    gao := fun y ↦ (hB y).2.2.2.2.1
    dJb := fun y ↦ (hB y).2.2.2.2.2.1
    gaq := fun y ↦ (hB y).2.2.2.2.2.2
    sample := s
    graph := F
    core := C
    complex := K
    marks := L
    homeomorph := H
    inverse := g
    clips := T
    b6I := hC
    bEi := hAC
    bem := hCO
    b7Y := hFc
    dYd := akw
    bgq := hsep
    aJU := hK
    bh6 := fun j ↦ ⟨(hL j).1, hK.subset (hL j).1, (hL j).2.2⟩
    iUZ := asp.aaN.trans aGr
    duF := (hL (.inl false)).2.1.trans hJR
    dJy := (hL (.inl true)).2.1.trans hJF
    cWk := fun j ↦ (hL (.inr j)).2.1.trans (bQh j)
    bbw := fun j ↦ ⟨(hT j).1, (hT j).2.1, (hT j).2.2.1,
      (hT j).2.2.2.trans (hL (.inr j)).2.1.symm⟩
    bnB := hH0
    b6b := asp.aaN.symm ▸ hgc
    aU4 := fun z ↦ hg ⟨z, asp.aaN.subset z.property⟩
    bbs := asp.aaN.symm ▸ abw
    kkE := r8
    dJc := ?_
  }⟩
  intro p hp
  obtain ⟨q, hq⟩ := ac6 p hp
  exact ⟨⟨g q, q.property.2⟩, hq⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem acwe
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {D₀ U₀ W₀ : Set E} {D₁ U₁ W₁ : Set F}
    {a b : E} {c d : F} {f : E → X} {g : F → X}
    (hD₀ : c8 (ℝ × ℝ) D₀ (U₀ ∪ W₀))
    (hD₁ : c8 (ℝ × ℝ) D₁ (U₁ ∪ W₁))
    (hU₀ : c8 ℝ U₀ {a, b})
    (hW₀ : c8 ℝ W₀ {a, b})
    (hU₁ : c8 ℝ U₁ {c, d})
    (hW₁ : c8 ℝ W₁ {c, d})
    (duE : U₀ ∩ W₀ = {a, b}) (gbw : U₁ ∩ W₁ = {c, d})
    (hab : a ≠ b) (hcd : c ≠ d)
    (hf : e5 e f D₀) (hg : e5 e g D₁)
    (hfi : InjOn f D₀) (hgi : InjOn g D₁)
    (himage : f '' W₀ = g '' W₁) (ha : f a = g c) (hb : f b = g d) :
    ∃ H : D₀ ≃ₜ D₁, H.f8 ∧
      (∀ x : W₀, f x = g (H ⟨x, hD₀.1 (Or.inr x.property)⟩)) ∧
      (∀ x : D₀, (x : E) ∈ U₀ ∪ W₀ ↔ (H x : F) ∈ U₁ ∪ W₁) ∧
      (∀ x : D₀, (x : E) ∈ U₀ ↔ (H x : F) ∈ U₁) ∧
      ∀ x : D₀, (x : E) ∈ W₀ ↔ (H x : F) ∈ W₁ := by
  have ksx : W₀ ⊆ D₀ := subset_union_right.trans hD₀.1
  have fyM : W₁ ⊆ D₁ := subset_union_right.trans hD₁.1
  have hfW : e5 e f W₀ := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJW, _⟩, _⟩, _⟩ := hW₀
    exact hJW ▸ hf.restrict_finite J hJ (hJW.subset.trans ksx)
  have hgW : e5 e g W₁ := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJW, _⟩, _⟩, _⟩ := hW₁
    exact hJW ▸ hg.restrict_finite J hJ (hJW.subset.trans fyM)
  obtain ⟨r, hr, hrv⟩ := keo he hW₀ hW₁ hfW hgW
    (hfi.mono ksx) (hgi.mono fyM) himage
  obtain ⟨u₀, hu₀, hu₀a, hu₀b⟩ := hU₀.aDH hab
  obtain ⟨w₀, hw₀, ftY, ftZ⟩ := hW₀.aDH hab
  obtain ⟨u₁, hu₁, hu₁c, hu₁d⟩ := hU₁.aDH hcd
  let w₁ := w₀.trans r
  have hw₁ : w₁.f8 := hw₀.trans hr
  have hw₁c : (w₁ 0 : F) = c := by
    apply hgi (fyM (w₁ 0).property) (fyM (hW₁.1 (by simp)))
    exact (hrv (w₀ 0)).symm.trans ((congrArg f ftY).trans ha)
  have hw₁d : (w₁ 1 : F) = d := by
    apply hgi (fyM (w₁ 1).property) (fyM (hW₁.1 (by simp)))
    exact (hrv (w₀ 1)).symm.trans ((congrArg f ftZ).trans hb)
  obtain ⟨B, hB, hBu, hBw⟩ := mXo duE gbw
    u₀ w₀ u₁ w₁ hu₀ hw₀ hu₁ hw₁ hu₀a hu₀b ftY ftZ hu₁c hu₁d hw₁c hw₁d
  obtain ⟨H, hH, hHB, aRy⟩ := hD₀.exists_extension hD₁ B hB
  have hHu (t : unitInterval) :
      (H ⟨u₀ t, hD₀.1 (Or.inl (u₀ t).property)⟩ : F) = u₁ t :=
    (congrArg Subtype.val (hHB ⟨u₀ t, Or.inl (u₀ t).property⟩)).trans (hBu t)
  have hHw (t : unitInterval) :
      (H ⟨w₀ t, ksx (w₀ t).property⟩ : F) = w₁ t :=
    (congrArg Subtype.val (hHB ⟨w₀ t, Or.inr (w₀ t).property⟩)).trans (hBw t)
  have hU (x : D₀) : (x : E) ∈ U₀ ↔ (H x : F) ∈ U₁ := by
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := u₀.surjective ⟨x, hx⟩
      have heq : (⟨u₀ t, hD₀.1 (Or.inl (u₀ t).property)⟩ : D₀) = x :=
        Subtype.ext (congrArg (fun z : U₀ ↦ (z : E)) ht)
      exact (heq ▸ hHu t).symm ▸ (u₁ t).property
    · intro hx
      obtain ⟨t, ht⟩ := u₁.surjective ⟨H x, hx⟩
      have heq := H.injective (Subtype.ext ((hHu t).trans (congrArg Subtype.val ht)))
      exact congrArg Subtype.val heq ▸ (u₀ t).property
  have hW (x : D₀) : (x : E) ∈ W₀ ↔ (H x : F) ∈ W₁ := by
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := w₀.surjective ⟨x, hx⟩
      have heq : (⟨w₀ t, ksx (w₀ t).property⟩ : D₀) = x :=
        Subtype.ext (congrArg (fun z : W₀ ↦ (z : E)) ht)
      exact (heq ▸ hHw t).symm ▸ (w₁ t).property
    · intro hx
      obtain ⟨t, ht⟩ := w₁.surjective ⟨H x, hx⟩
      have heq := H.injective (Subtype.ext ((hHw t).trans (congrArg Subtype.val ht)))
      exact congrArg Subtype.val heq ▸ (w₀ t).property
  refine ⟨H, hH, ?_, aRy, hU, hW⟩
  intro x
  obtain ⟨t, rfl⟩ := w₀.surjective x
  rw [hHw t]
  exact hrv (w₀ t)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.ccZ
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acu3
    {X ι E : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (D U W : Bool → Set E) (a b : Bool → E) (f : Bool → E → X)
    (hD : ∀ i, c8 P2 (D i) (U i ∪ W i))
    (hU : ∀ i, c8 ℝ (U i) {a i, b i})
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hUW : ∀ i, U i ∩ W i = {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (hf : ∀ i, e5 e (f i) (D i)) (hfi : ∀ i, InjOn (f i) (D i))
    (himage : f false '' W false = f true '' W true)
    (ha : f false (a false) = f true (a true))
    (hb : f false (b false) = f true (b true)) :
    ∃ C : ∀ i, half i ≃ₜ D i, (∀ i, (C i).f8) ∧
      (∀ x : aAh,
        f false (C false ⟨x, (cL0 false).1 (egR false x.property)⟩) =
        f true (C true ⟨x, (cL0 true).1 (egR true x.property)⟩)) ∧
      (∀ i (x : half i), (C i x : E) ∈ U i ↔ (x : P2) ∈ frontier whole) ∧
      ∀ i (x : half i), (C i x : E) ∈ W i ↔ (x : P2) ∈ aAh := by
  have hWD (i : Bool) : W i ⊆ D i := subset_union_right.trans (hD i).1
  have hfW (i : Bool) : e5 e (f i) (W i) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJW, _⟩, _⟩, _⟩ := hW i
    exact hJW ▸ (hf i).restrict_finite J hJ (hJW.subset.trans (hWD i))
  obtain ⟨r, hr, hrv⟩ := keo he (hW false) (hW true)
    (hfW false) (hfW true) ((hfi false).mono (hWD false))
    ((hfi true).mono (hWD true)) himage
  obtain ⟨w₀, hw₀, ftY, ftZ⟩ := (hW false).aDH (hab false)
  let w : ∀ i, unitInterval ≃ₜ W i := Bool.rec w₀ (w₀.trans r)
  have hw (i : Bool) : (w i).f8 := by
    cases i
    · exact hw₀
    · exact hw₀.trans hr
  have hwa (i : Bool) : (w i 0 : E) = a i := by
    cases i
    · exact ftY
    · apply hfi true (hWD true (w true 0).property) (hWD true ((hW true).1 (by simp)))
      exact (hrv (w₀ 0)).symm.trans ((congrArg (f false) ftY).trans ha)
  have hwb (i : Bool) : (w i 1 : E) = b i := by
    cases i
    · exact ftZ
    · apply hfi true (hWD true (w true 1).property) (hWD true ((hW true).1 (by simp)))
      exact (hrv (w₀ 1)).symm.trans ((congrArg (f false) ftZ).trans hb)
  obtain ⟨v, hv, hv0, hv1⟩ := dIi.aDH
    (show ((0, 1) : P2) ≠ (0, 0) by norm_num)
  obtain ⟨V, hV⟩ := qUd
  let q (i : Bool) : aAh ≃ₜ W i := v.symm.trans (w i)
  have hq (i : Bool) : (q i).f8 := hv.symm.trans (hw i)
  have hq0 (i : Bool) : (q i ⟨(0, 1), dIi.1 (by simp)⟩ : E) = a i := by
    have h0 : (⟨(0, 1), dIi.1 (by simp)⟩ : aAh) = v 0 := Subtype.ext hv0.symm
    simp only [h0, q, Homeomorph.trans_apply, v.symm_apply_apply, hwa]
  have hq1 (i : Bool) : (q i ⟨(0, 0), dIi.1 (by simp)⟩ : E) = b i := by
    have h1 : (⟨(0, 0), dIi.1 (by simp)⟩ : aAh) = v 1 := Subtype.ext hv1.symm
    simp only [h1, q, Homeomorph.trans_apply, v.symm_apply_apply, hwb]
  have hex (i : Bool) := kfa
    ((hV i).2.1.symm ▸ cL0 i) (hD i) (hV i).1 dIi (hU i)
    (hV i).2.2.1 (hUW i) (q i) (hq i) (hq0 i) (hq1 i)
  choose C hC e1w hCU hCW using hex
  refine ⟨C, hC, ?_, ?_, ?_⟩
  · intro x
    rw [e1w false x, e1w true x]
    exact hrv (w₀ (v.symm x))
  · intro i x
    exact (hCU i x).symm.trans ((hV i).2.2.2 x x.property).symm
  · exact fun i x ↦ (hCW i x).symm
end PoincareMT.aY.dO.Annuli.ccZ
end
section
open Set Geometry aoI
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
theorem mKE
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d r : Set E} {c q : Set F} {f : E → X} {g : F → X}
    (hd : c8 P2 d r) (hc : c8 P2 c q)
    (hf : e5 e f d) (hg : e5 e g c)
    (hfi : InjOn f d) (hgi : InjOn g c)
    (lW : f '' r = g '' q) (hinter : (f '' d) ∩ (g '' c) = f '' r) :
    Nonempty (oG e ((f '' d) ∪ (g '' c))) := by
  obtain ⟨H, hH, aRy⟩ := (dtJ 1).buh hd
  obtain ⟨u, hu, aw6⟩ := hH
  have azI : MapsTo u (cap 1) d := by
    intro x hx
    rw [← aw6 ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hui : InjOn u (cap 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aw6 ⟨x, hx⟩).trans (hxy.trans (aw6 ⟨y, hy⟩).symm))))
  have dgx : u '' cap 1 = d := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr azI
    · intro y hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (aw6 x).symm.trans (congrArg Subtype.val hx)⟩
  have krJ : u '' rim = r := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hm := (aRy ⟨x, (dtJ 1).1 hx⟩).mp hx
      rwa [aw6] at hm
    · intro y hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hd.1 hy⟩
      have hm : (x : P3) ∈ rim := (aRy x).mpr (by rw [hx]; exact hy)
      exact ⟨x, hm, (aw6 x).symm.trans (congrArg Subtype.val hx)⟩
  have hfu : e5 e (f ∘ u) (cap 1) := by
    have m3x := hu
    obtain ⟨K, hK, hKs, _⟩ := m3x
    rw [← hKs]
    exact hf.afH K hK (hKs.symm ▸ hu)
      (fun _ hx => azI (hKs.subset hx))
  have rzF : InjOn (f ∘ u) (cap 1) := hfi.comp hui azI
  have acpy : (f ∘ u) '' rim = g '' q := by rw [image_comp, krJ, lW]
  obtain ⟨er, her, f6u⟩ := rzE he
    (dtJ 1) hc hfu hg rzF hgi acpy
  obtain ⟨G, hG, duu, _⟩ := gbT.exists_extension hc er her
  obtain ⟨v, hv, atL⟩ := hG
  have aBr : MapsTo v disk c := by
    intro x hx
    rw [← atL ⟨x, hx⟩]
    exact (G ⟨x, hx⟩).property
  have hvi : InjOn v disk := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((atL ⟨x, hx⟩).trans (hxy.trans (atL ⟨y, hy⟩).symm))))
  have bJC : v '' disk = c := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr aBr
    · intro y hy
      obtain ⟨x, hx⟩ := G.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (atL x).symm.trans (congrArg Subtype.val hx)⟩
  have hgv : e5 e (g ∘ v) disk := by
    have gbv := hv
    obtain ⟨K, hK, hKs, _⟩ := gbv
    rw [← hKs]
    exact hg.afH K hK (hKs.symm ▸ hv)
      (fun _ hx => aBr (hKs.subset hx))
  have hagree : EqOn (f ∘ u) (g ∘ v) rim := by
    intro x hx
    have hvx : v x = (er ⟨x, hx⟩ : F) :=
      (atL ⟨x, gbT.1 hx⟩).symm.trans
        (congrArg Subtype.val (duu ⟨x, hx⟩))
    exact (f6u ⟨x, hx⟩).trans (congrArg g hvx.symm)
  have aAb : ((f ∘ u) '' cap 1) ∩ ((g ∘ v) '' disk) = (f ∘ u) '' rim := by
    rw [image_comp, image_comp, image_comp, dgx, bJC, krJ, hinter]
  have hs := acpu he hfu hgv
    rzF (hgi.comp hvi aBr) hagree aAb
  simpa only [image_comp, dgx, bJC] using hs
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.acuN
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (hR : Qe R) (hconn : IsConnected R) :
    ∃ (s : Finset R) (K : SimplicialComplex ℝ (s → ℝ × V3))
      (HB : K.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X)
      (eps : ℝ) (G : C(R, R)),
      K.faces.Finite ∧ 0 < eps ∧ eps < 1 ∧
      e5 e c (K.space ×ˢ Icc (0 : ℝ) 1) ∧
      IsEmbedding (fun z : (K.space ×ˢ Icc (0 : ℝ) 1) => c z) ∧
      (∀ z, z ∈ K.space ×ˢ Icc (0 : ℝ) 1 → c z ∈ R) ∧
      (∀ x : K.space, c (x, 0) = HB x) ∧
      (∀ z : (K.space ×ˢ Icc (0 : ℝ) 1), c z ∈ frontier R ↔ z.val.2 = 0) ∧
      Function.Injective G ∧ aa8 e e G ∧
      _root_.Set.range (fun x => (G x : X)) = R \ (c '' (K.space ×ˢ Ico (0 : ℝ) (eps / 2))) ∧
      (∀ z : (K.space ×ˢ Icc (0 : ℝ) eps), ∀ x : R, (x : X) = c z →
        (G x : X) = c (z.val.1, eps / 2 + z.val.2 / 2)) ∧
      (∀ x : R, (x : X) ∉ c '' (K.space ×ˢ Icc (0 : ℝ) eps) → G x = x) ∧
      _root_.Set.range (fun x => (G x : X)) ⊆ interior R ∧
      (∀ d, 0 < d → d ≤ eps →
        IsOpen ((Subtype.val : R → X) ⁻¹' (c '' (K.space ×ˢ Ico (0 : ℝ) d)))) := by
  classical
  obtain ⟨s, K, HB, c, hK, hc, hi, hm, hb, hp, delta, hd, a8Z, _, ho⟩ :=
    he.i1n hR
      (he.cDZ hconn).nonempty isOpen_univ (subset_univ _)
  let eps := delta / 2
  have oQ : 0 < eps := half_pos hd
  have hed : eps < delta := half_lt_self hd
  have hd1 : delta ≤ 1 := by linarith
  have hBsub : K.space ×ˢ Icc (0 : ℝ) delta ⊆ K.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hd1⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK hd
  have kqW : e5 e c (K.space ×ˢ Icc (0 : ℝ) delta) :=
    hJs ▸ hc.restrict_finite J hJ (hJs.subset.trans hBsub)
  have cW : frontier R ⊆ c '' (K.space ×ˢ Icc (0 : ℝ) eps) := by
    intro x hx
    obtain ⟨z, hz⟩ := HB.surjective ⟨x, hx⟩
    exact ⟨(z, 0), ⟨z.property, le_rfl, oQ.le⟩, (hb z).trans (congrArg Subtype.val hz)⟩
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨G, hGi, anu, dWN, axV, anQ⟩ :=
    acuQ e he K hK oQ hed c kqW
      (hi.comp (IsEmbedding.inclusion hBsub)) (hm.mono_left hBsub)
      (ho eps oQ hed.le) (ho delta hd le_rfl) cW ⟨x₀, hx₀⟩
  refine ⟨s, K, HB, c, eps, G, hK, oQ, hed.trans_le hd1, hc, hi, hm, hb, hp,
    hGi, anu, dWN, ?_, anQ, ?_, fun d hd' hde => ho d hd' (hde.trans hed.le)⟩
  · intro z x hx
    have heq : x = (⟨c z, hm ⟨z.property.1, z.property.2.1,
        z.property.2.2.trans (hed.le.trans hd1)⟩⟩ : R) := Subtype.ext hx
    rw [heq]
    exact axV z
  · intro x hx
    obtain ⟨hxR, biw⟩ := dWN.subset hx
    apply (mem_interior_iff_notMem_frontier hxR).mpr
    intro ag8
    obtain ⟨z, hz⟩ := HB.surjective ⟨x, ag8⟩
    exact biw ⟨(z, 0), ⟨z.property, le_rfl, half_pos oQ⟩,
      (hb z).trans (congrArg Subtype.val hz)⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.rAs
    {E Z V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc Z] [Qd ℝ Z] [FiniteDimensional ℝ Z]
    [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
    [Qb X] {e : ι → Qa X V}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qf p × Qf p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (J : SimplicialComplex ℝ Z) (hJ : J.faces.Finite)
    {r : Z → P2} (hr : Qh r J.space)
    (hf : e5 e
      (fun z => (h (((r z).1 : Qf p), ((r z).2 : Qf p)) : X)) J.space) :
    fF r J.space := by
  have hp : 0 < p := Fact.out
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    ((J.adC hJ).image_of_continuousOn hr).isBounded
  let d := |B| + 1
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨P, hP, hPs, _⟩, _⟩, _⟩ :=
    (aa2 (show -d < d by linarith)).prod
      (aa2 (show -d < d by linarith))
  have hrP : MapsTo r J.space P.space := by
    intro z hz
    rw [hPs]
    have hnorm : ‖r z‖ ≤ d := (hB _ ⟨z, hz, rfl⟩).trans
      ((le_abs_self B).trans (by dsimp [d]; linarith))
    exact ⟨abs_le.mp ((show |(r z).1| ≤ ‖r z‖ by
        simpa only [Real.norm_eq_abs] using norm_fst_le (r z)).trans hnorm),
      abs_le.mp ((show |(r z).2| ≤ ‖r z‖ by
        simpa only [Real.norm_eq_abs] using norm_snd_le (r z)).trans hnorm)⟩
  let f (z : P2) : X := h ((z.1 : Qf p), (z.2 : Qf p))
  have hfP : e5 e f P.space :=
    M.nfq H F hF aos h hvalue P hP
      ((P.wY (ContinuousAffineMap.id ℝ P2)).afb hP)
  have hlocal : IsLocallyInjective (fun z : P.space => f z) := by
    intro z
    let Q := (AddCircle.openPartialHomeomorphCoe p (z.1.1 - p / 2)).prod
      (AddCircle.openPartialHomeomorphCoe p (z.1.2 - p / 2))
    have hzQ : (z : P2) ∈ Q.source := by
      change (z.1.1 ∈ Ioo (z.1.1 - p / 2) (z.1.1 - p / 2 + p)) ∧
        (z.1.2 ∈ Ioo (z.1.2 - p / 2) (z.1.2 - p / 2 + p))
      constructor <;> constructor <;> linarith
    refine ⟨(Subtype.val : P.space → P2) ⁻¹' Q.source,
      Q.open_source.preimage continuous_subtype_val, hzQ, ?_⟩
    intro x hx y hy heq
    apply Subtype.ext
    apply Q.injOn hx hy
    exact h.injective (Subtype.ext heq)
  exact hfP.na4 lV P hP hlocal
    J hJ hr hrP hf
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem aGT.actw
    {E V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qd ℝ V]
    [Qb X] {e : ι → Qa X V}
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E} {S C₀ C₁ : Set X}
    (M : aGT p K) (H : K.space ≃ₜ S)
    (F : E → X) (hF : e5 e F K.space)
    (aos : ∀ x : K.space, F x = (H x : X))
    (h : (Qf p × Qf p) ≃ₜ S)
    (hvalue : ∀ z : Square p, h (projection p z) = H (M.map z))
    (A : P2 ≃ᴬ[ℝ] P2) {U : Set P2} (hU : IsOpen U) (hAU : A 0 ∈ U)
    (dHQ : ∀ z, ∀ _ : A z ∈ U,
      (h (((A z).1 : Qf p), ((A z).2 : Qf p)) : X) ∈ C₀ ↔ z.2 = 0)
    (b45 : ∀ z, ∀ _ : A z ∈ U,
      (h (((A z).1 : Qf p), ((A z).2 : Qf p)) : X) ∈ C₁ ↔ z.1 = 0) :
    ∃ d : ℝ, 0 < d ∧ ∃ u : P2 → X,
      e5 e u (Icc (-d) d ×ˢ Icc (-d) d) ∧
      InjOn u (Icc (-d) d ×ˢ Icc (-d) d) ∧
      MapsTo u (Icc (-d) d ×ˢ Icc (-d) d) S ∧
      u 0 = (h (((A 0).1 : Qf p), ((A 0).2 : Qf p)) : X) ∧
      (∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d, u z ∈ C₀ ↔ z.2 = 0) ∧
      ∀ z ∈ Icc (-d) d ×ˢ Icc (-d) d, u z ∈ C₁ ↔ z.1 = 0 := by
  have hp : 0 < p := Fact.out
  let Q := (AddCircle.openPartialHomeomorphCoe p ((A 0).1 - p / 2)).prod
    (AddCircle.openPartialHomeomorphCoe p ((A 0).2 - p / 2))
  have hAQ : A 0 ∈ Q.source := by
    change ((A 0).1 ∈ Ioo ((A 0).1 - p / 2) ((A 0).1 - p / 2 + p)) ∧
      ((A 0).2 ∈ Ioo ((A 0).2 - p / 2) ((A 0).2 - p / 2 + p))
    constructor <;> constructor <;> linarith
  have hopen : IsOpen (A ⁻¹' (U ∩ Q.source)) :=
    (hU.inter Q.open_source).preimage A.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hAU, hAQ⟩
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  have agg (z : P2) (hz : z ∈ Icc (-d) d ×ˢ Icc (-d) d) : A z ∈ U ∩ Q.source := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, max_lt_iff]
    exact ⟨(abs_le.mpr hz.1).trans_lt (half_lt_self hε),
      (abs_le.mpr hz.2).trans_lt (half_lt_self hε)⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    (aa2 (show -d < d by linarith)).prod
      (aa2 (show -d < d by linarith))
  let u (z : P2) : X := h (((A z).1 : Qf p), ((A z).2 : Qf p))
  have hu : e5 e u (Icc (-d) d ×ˢ Icc (-d) d) := by
    rw [← hJs]
    exact M.nfq H F hF aos h hvalue J hJ
      ((J.wY A.toContinuousAffineMap).afb hJ)
  refine ⟨d, hd, u, hu, ?_, fun _ _ => (h _).property, rfl, ?_, ?_⟩
  · intro z hz w hw heq
    apply A.injective
    apply Q.injOn (agg z hz).2 (agg w hw).2
    exact h.injective (Subtype.ext heq)
  · intro z hz
    exact dHQ z (agg z hz).1
  · intro z hz
    exact b45 z (agg z hz).1
end PoincareMT.aY.aqa
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr2
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (B : Qa X V3)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
    (hU : IsOpen U) (p q : V3) (hpq : p ≠ q)
    (htarget : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t ∈ B.target)
    (hpS : B.symm p ∉ (f '' Source.space)) (hqS : B.symm q ∉ (f '' Source.space))
    (mJ : ∀ t ∈ Ioo (0 : ℝ) 1, B.symm (AffineMap.lineMap p q t) ∈ U) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qe C ∧ C ⊆ U ∧ EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (G ∘ f) Source.space ∧
      ((G '' (f '' Source.space)) ∩ (B.symm '' segment ℝ p q)).Finite ∧
      ∀ x ∈ segment ℝ p q, B.symm x ∈ G '' (f '' Source.space) →
        ∃ (V : Set V3) (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] V3),
          IsOpen V ∧ x ∈ V ∧ V ⊆ B.target ∧ F 0 = x ∧
          (∀ z, F z ∈ V → (B.symm (F z) ∈ G '' (f '' Source.space) ↔ z.2 = 0)) ∧
          ∀ z, F z ∈ V → (F z ∈ segment ℝ p q ↔ z.1 = 0) := by
  classical
  have hS : IsClosed (f '' Source.space) :=
    ((Source.adC axH).image_of_continuousOn hf.continuousOn).isClosed
  obtain ⟨_, _, _, _, J, _, _, _, _, _, hJ, _, hcv, hJB, hJU,
      axW, _, _, cW⟩ :=
    kdc (by simp) B hS hU p q hpq
      htarget hpS hqS mJ
  obtain ⟨P, hP, hPs, hPJ, hPc, hlocal⟩ := hf.ne8
    (by simp) Source axH B hB J hJ hJB
  obtain ⟨D, hD, hDs⟩ := J.fsM hJ hcv
  obtain ⟨P0, hP0, bgh⟩ := P.a2f D hP hD
  have cD0 : P0.space = P.space ∩ frontier J.space := by rw [bgh, hDs]
  have ego : segment ℝ p q ⊆ B.target := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    exact htarget t ht
  have cVb : Disjoint P0.space (segment ℝ p q) := by
    apply disjoint_left.mpr
    intro x hx hxe
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset hxe
    have hxp := cD0.subset hx
    exact cW t ht hxp.2 ((hlocal _ (hPJ hxp.1)).mpr hxp.1)
  obtain ⟨T, hT, hTf, hTs⟩ :=
    SimplicialComplex.gQZ (fun _ : Unit => p)
      (fun _ : Unit => q) (fun _ => hpq)
      (by intro i j; simp only [inter_self, convexHull_pair]; exact subset_refl _)
  have b0B : T.space = segment ℝ p q := by simpa only [iUnion_const] using hTs
  have hpair : ({p, q} : Finset V3) ∈ T.faces :=
    (hTf _).mpr ⟨by simp, (), subset_refl _⟩
  have iNv : ({p, q} : Finset V3).card = 2 := by simp [hpq]
  have f6r : convexHull ℝ (({p, q} : Finset V3) : Set V3) = segment ℝ p q := by
    simp only [Finset.coe_pair, convexHull_pair]
  have hTv : T.vertices ⊆ segment ℝ p q := T.vertices_subset_space.trans b0B.subset
  have aeu : Disjoint P0.space T.vertices := cVb.mono_right hTv
  have alO (a : Finset V3) (ha : a ∈ T.faces) (_ : a.card = 2) :
      (P0.space ∩ convexHull ℝ (a : Set V3)).Finite := by
    have hdis : Disjoint P0.space (convexHull ℝ (a : Set V3)) :=
      cVb.mono_right ((T.convexHull_subset_space ha).trans b0B.subset)
    rw [hdis.inter_eq]
    exact finite_empty
  obtain ⟨H, A, G, _, _, _, _, _, hAe, _, hGB, anQ, _, anu, apS,
      hGA, abp⟩ :=
    iMq (by simp) e he B hB J P P0 T
      hJ hP hP0 hT hcv (cD0.subset.trans inter_subset_left) hPJ hJB
      (fun _ hx => cD0.symm.subset hx) hPc aeu alO (f '' Source.space) hlocal zero_lt_one
  have egp (x : V3) (hxe : x ∈ segment ℝ p q)
      (hxS : B.symm x ∈ G '' (f '' Source.space)) : x ∈ interior J.space := by
    by_contra hxJ
    have hfix : G (B.symm x) = B.symm x := by
      rw [hGB x (ego hxe), H.outside 1 x hxJ]
    obtain ⟨y, hy, hxy⟩ := hxS
    have heq : y = B.symm x := G.injective (hxy.trans hfix.symm)
    have ajL : B.symm x ∈ (f '' Source.space) := heq ▸ hy
    obtain ⟨t, ht, rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset hxe
    exact hxJ (axW t ht ajL).2
  have hfinite : (A.space ∩ segment ℝ p q).Finite := by
    simpa only [f6r] using hAe _ hpair iNv.le
  let C := B.symm '' J.space
  have hC : Qe C := (J.adC hJ).image_of_continuousOn
    (B.symm.continuousOn.mono hJB)
  refine ⟨G, C, hC, hJU, anQ, anu, apS, hf.cwp Source axH G hcover anu, ?_, ?_⟩
  · apply (hfinite.image B.symm).subset
    rintro y ⟨hyS, x, hxe, rfl⟩
    exact ⟨x, ⟨(hGA x (interior_subset (egp x hxe hyS))).mp hyS, hxe⟩, rfl⟩
  · intro x hxe hxS
    have hxJ := egp x hxe hxS
    have hxA : x ∈ A.space := (hGA x (interior_subset hxJ)).mp hxS
    have gRo : x ∉ P0.space := fun hx => disjoint_left.mp cVb hx hxe
    obtain ⟨V, F, hV, hxV, hVB, _, hF, hFs, hFe⟩ :=
      abp _ hpair iNv x ⟨hxA, f6r.symm.subset hxe⟩ hxJ gRo
    exact ⟨V, F, hV, hxV, hVB, hF, hFs, by simpa only [f6r] using hFe⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr0
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {U : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf : e5 e f Source.space)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hU : IsOpen U) {p : X} (hp : p ∈ U) :
    ∃ (G : X ≃ₜ X) (C : Set X),
      Qe C ∧ C ⊆ U ∧ EqOn G id Cᶜ ∧
      (∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      e5 e (G ∘ f) Source.space ∧ p ∉ G '' (f '' Source.space) := by
  classical
  obtain ⟨i, hpi⟩ := hcover p
  let B := e i
  let O := B '' (U ∩ B.source)
  have hO : IsOpen O := B.isOpen_image_of_subset_source
    (hU.inter B.open_source) inter_subset_right
  have hpO : B p ∈ O := ⟨p, ⟨hp, hpi⟩, rfl⟩
  obtain ⟨r, J, hr, hJ, hJs, hJO, _, _⟩ :=
    SimplicialComplex.ef5 hO hpO
  have hJB : J.space ⊆ B.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hJO hx
    exact B.map_source hy.2
  have hpJ : B p ∈ interior J.space := by
    rw [hJs]
    exact ball_subset_interior_closedBall (mem_ball_self (by positivity : 0 < 3 * r))
  have hcv : Convex ℝ J.space := hJs.symm ▸ convex_closedBall (B p) (3 * r)
  obtain ⟨P, hP, hPs, hPJ, hPc, hlocal⟩ := hf.ne8
    (by simp) Source axH B (fun j => he j i) J hJ hJB
  obtain ⟨D, hD, hDs⟩ := J.fsM hJ hcv
  obtain ⟨P0, hP0, bgh⟩ := P.a2f D hP hD
  have cD0 : P0.space = P.space ∩ frontier J.space := by rw [bgh, hDs]
  obtain ⟨T, hT, hTs⟩ :=
    SimplicialComplex.eBB (B p) (le_refl (0 : ℝ))
  have ds7 : T.space = {B p} := by simpa only [closedBall_zero] using hTs
  have hTv : T.vertices ⊆ {B p} := T.vertices_subset_space.trans ds7.subset
  have hpT : B p ∈ T.vertices := by
    obtain ⟨a, ha, _⟩ := SimplicialComplex.mem_space_iff.mp
      (ds7.symm.subset (mem_singleton (B p)))
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces ha
    have hvT : v ∈ T.vertices := T.down_closed ha
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact (mem_singleton_iff.mp (hTv hvT)) ▸ hvT
  have hTc (a : Finset V3) (ha : a ∈ T.faces) : a.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact (mem_singleton_iff.mp (ds7.subset (T.subset_space ha hx))).trans
      (mem_singleton_iff.mp (ds7.subset (T.subset_space ha hy))).symm
  have cVb : Disjoint P0.space T.vertices := by
    apply disjoint_left.mpr
    intro x hx hxt
    have hxp : x = B p := mem_singleton_iff.mp (hTv hxt)
    have ag8 : x ∈ frontier J.space := (cD0.subset hx).2
    exact disjoint_left.mp disjoint_interior_frontier hpJ (hxp ▸ ag8)
  obtain ⟨_, A, G, _, _, _, _, hAv, _, _, _, anQ, _, anu, apS, hGA, _⟩ :=
    iMq (by simp) e he B (fun j => he j i)
      J P P0 T hJ hP hP0 hT hcv (cD0.subset.trans inter_subset_left)
      hPJ hJB (fun _ hx => cD0.symm.subset hx) hPc cVb
      (by intro a ha hac; have h := hTc a ha; omega) (f '' Source.space) hlocal zero_lt_one
  let C := B.symm '' J.space
  have hC : Qe C := (J.adC hJ).image_of_continuousOn
    (B.symm.continuousOn.mono hJB)
  have hCU : C ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hJO hx
    rw [B.left_inv hy.2]
    exact hy.1
  refine ⟨G, C, hC, hCU, anQ, anu, apS, hf.cwp Source axH G hcover anu, ?_⟩
  intro hpG
  have iMr : B.symm (B p) ∈ G '' (f '' Source.space) := by simpa only [B.left_inv hpi] using hpG
  exact disjoint_left.mp hAv ((hGA (B p) (interior_subset hpJ)).mp iMr) hpT
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem acrl
    {E X : Type*} [Qb E] [Qb X]
    {Source rim : Set E} {R : Set X} {f : E → X}
    (hf : Qh f Source) (hmap : MapsTo f Source R)
    (kZ : ∀ x ∈ Source, f x ∈ frontier R ↔ x ∈ rim)
    (hconnected : IsPreconnected (Source \ rim))
    (F : X ≃ₜ X) (afW : EqOn F id (frontier R))
    {a : E} (ha : a ∈ Source \ rim) (axB : F (f a) = f a) :
    MapsTo (F ∘ f) Source R ∧
      (∀ x ∈ Source, (F ∘ f) x ∈ frontier R ↔ x ∈ rim) ∧
      EqOn (F ∘ f) f (Source ∩ rim) ∧
      MapsTo (F ∘ f) (Source \ rim) (interior R) := by
  have cW (x : X) : F x ∈ frontier R ↔ x ∈ frontier R := by
    constructor
    · intro hx
      have heq : F x = x := F.injective (afW hx)
      exact heq ▸ hx
    · intro hx
      simpa only [afW hx, id_eq] using hx
  have hdisjoint : Disjoint ((F ∘ f) '' (Source \ rim)) (frontier R) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    exact hx.2 ((kZ x hx.1).mp ((cW (f x)).mp hy))
  have lU : (F ∘ f) '' (Source \ rim) ⊆ interior R := by
    apply (hconnected.image (F ∘ f)
      (F.continuous.comp_continuousOn (hf.mono sdiff_subset))).eBI
      hdisjoint
    refine ⟨f a, ⟨a, ha, axB⟩, ?_⟩
    by_contra hn
    exact ha.2 ((kZ a ha.1).mp ⟨subset_closure (hmap ha.1), hn⟩)
  refine ⟨?_, fun x hx => (cW (f x)).trans (kZ x hx), ?_, ?_⟩
  · intro x hx
    by_cases hxr : x ∈ rim
    · change F (f x) ∈ R
      rw [afW ((kZ x hx).mpr hxr)]
      exact hmap hx
    · exact interior_subset (lU (mem_image_of_mem (F ∘ f) ⟨hx, hxr⟩))
  · intro x hx
    exact afW ((kZ x hx.1).mpr hx.2)
  · exact fun _ hx => lU (mem_image_of_mem (F ∘ f) hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cFi
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aco1
    {X ι E F : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {d r : Set E} {c q : Set F} {φ : E → X} {f : F → X}
    (hd : c8 P2 d r) (hc : c8 P2 c q)
    (hφ : e5 e φ r) (hf : e5 e f c)
    (hφi : InjOn φ r) (hfi : InjOn f c) (lW : φ '' r = f '' q) :
    ∃ g : E → X, e5 e g d ∧ InjOn g d ∧
      EqOn g φ r ∧ g '' d = f '' c ∧ g '' r = f '' q := by
  classical
  let : CompactSpace c := isCompact_iff_compactSpace.mp hc.isCompact
  let H := hf.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hfi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let gr : c ≃ₜ (f '' c) := H.trans (Homeomorph.setCongr (image_eq_range f c).symm)
  have hφr : MapsTo φ r (f '' c) := by
    intro x hx
    exact image_mono hc.1 (lW.subset ⟨x,hx,rfl⟩)
  let k : E → F := fun x => if hx : x ∈ r then gr.symm ⟨φ x,hφr hx⟩ else 0
  have aCY (x : r) : k x = (gr.symm ⟨φ x,hφr x.property⟩ : F) := by
    simp only [k,dif_pos x.property]
  have hkc : MapsTo k r c := by
    intro x hx
    rw [aCY ⟨x,hx⟩]
    exact (gr.symm ⟨φ x,hφr hx⟩).property
  have hvalue (x : E) (hx : x ∈ r) : f (k x) = φ x := by
    rw [aCY ⟨x,hx⟩]
    exact congrArg Subtype.val (gr.apply_symm_apply ⟨φ x,hφr hx⟩)
  have c9r : Qh k r := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (gr.symm.continuous.comp
      (hφ.continuousOn.domRestrict.subtype_mk (fun x => hφr x.property)))
    convert h using 1
    funext x
    exact aCY x
  obtain ⟨n,P,_,hP,hPr⟩ := hd.bIv
  let J := P.aSn hP
  have hJ := P.bew hP
  have hJr : J.space = r := (P.a69 hP).trans hPr
  have hk : fF k r := by
    rw [← hJr]
    exact hf.a4T he hfi J hJ (c9r.mono hJr.subset)
      (fun _ hx => hkc (hJr.subset hx))
      ((hJr.symm ▸ hφ).congr (fun x hx => (hvalue x (hJr.subset hx)).symm))
  have hki : InjOn k r := by
    intro x hx y hy hxy
    apply hφi hx hy
    rw [← hvalue x hx,← hvalue y hy,hxy]
  have aMM : k '' r = q := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,hyx⟩ := lW.subset ⟨x,hx,rfl⟩
      exact hfi (hc.1 hy) (hkc hx) (hyx.trans (hvalue x hx).symm) ▸ hy
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := lW.symm.subset ⟨y,hy,rfl⟩
      exact ⟨x,hx,hfi (hkc hx) (hc.1 hy) ((hvalue x hx).trans hxy)⟩
  obtain ⟨B,hB,a2K⟩ := hk.akI hki
  let b := B.trans (Homeomorph.setCongr aMM)
  have hb : b.f8 := hB.setCongr rfl aMM
  obtain ⟨G,hG,hGr,_⟩ := hd.exists_extension hc b hb
  obtain ⟨v,hv,atL⟩ := hG
  have aBr : MapsTo v d c := by
    intro x hx
    rw [← atL ⟨x,hx⟩]
    exact (G ⟨x,hx⟩).property
  have hvi : InjOn v d := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((atL ⟨x,hx⟩).trans (hxy.trans (atL ⟨y,hy⟩).symm))))
  have bJC : v '' d = c := by
    apply Subset.antisymm (image_subset_iff.mpr aBr)
    intro y hy
    obtain ⟨x,hx⟩ := G.surjective ⟨y,hy⟩
    exact ⟨x,x.property,(atL x).symm.trans (congrArg Subtype.val hx)⟩
  have aas : EqOn (f ∘ v) φ r := by
    intro x hx
    have hvr : v x = k x := (atL ⟨x,hd.1 hx⟩).symm.trans
      ((congrArg Subtype.val (hGr ⟨x,hx⟩)).trans (a2K ⟨x,hx⟩))
    exact (congrArg f hvr).trans (hvalue x hx)
  have hPL : e5 e (f ∘ v) d := by
    obtain ⟨K,hK,hKs,_⟩ := hv
    exact hKs ▸ hf.afH K hK
      ⟨K,hK,rfl,by assumption⟩ (fun _ hx => aBr (hKs ▸ hx))
  refine ⟨f ∘ v,hPL,hfi.comp hvi aBr,aas,?_,?_⟩
  · rw [image_comp,bJC]
  · rw [aas.image_eq,lW]
end PoincareMT.aY.dO.Annuli.cFi
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X] [CompactSpace X]
  {e : ι → Qa X V3} {R A U : Set X}
theorem j3.rqy
    (he : j3 e R) (hR : Qe R) (heA : j3 e A) (hA : Qe A)
    (hU : IsOpen U) (hAU : A ⊆ U)
    {f : X → ℝ} (hf : Qh f U)
    (asx : ∀ i, k7 (f ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U))
    (hpos : ∀ x ∈ A, x ∈ interior R ↔ 0 < f x)
    (hzero : ∀ x ∈ A, x ∈ frontier R ↔ f x = 0)
    {r : ℝ} (hr : 0 < r) (hbound : ∀ x ∈ A, |f x| ≤ r) :
    ∃ g : X → ℝ, Qg g ∧
      (∀ i, k7 (g ∘ (e i).symm) (e i).target) ∧
      EqOn g f A ∧ (∀ x, |g x| ≤ r) ∧
      ∀ x, (x ∈ frontier R ↔ g x = 0) ∧
        (x ∈ interior R ↔ 0 < g x) ∧ (x ∉ R ↔ g x < 0) := by
  obtain ⟨a, _, _, _, hac, ha, haf, aHQ, _⟩ :=
    OpenPartialHomeomorph.m85 e he.compatible he.cover
      hA hU hAU hf asx hr hbound
  obtain ⟨b, hbc, hb, ejw⟩ := he.rqk hR
    isOpen_interior.isClosed_compl.isCompact
  have hp (x : X) (hx : x ∈ A) : 0 < a x ↔ 0 < b x := by
    rw [haf hx]
    exact (hpos x hx).symm.trans (ejw x).2.2.1
  have hz (x : X) (hx : x ∈ A) : a x = 0 ↔ b x = 0 := by
    rw [haf hx]
    exact (hzero x hx).symm.trans (ejw x).2.1
  obtain ⟨g, hgc, hg, hga, dvs⟩ := heA.kpy hA hbc hac hb ha
    hp hz hr (fun x _ => aHQ x)
  exact ⟨g, hgc, hg, hga.trans haf, fun x => (dvs x).1, fun x =>
    ⟨(ejw x).2.1.trans (dvs x).2.2.1.symm,
      (ejw x).2.2.1.trans (dvs x).2.1.symm,
      (ejw x).2.2.2.trans (dvs x).2.2.2.symm⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.rqV
    {X Y ι : Type*} [Qb X] [Qb Y]
    {e : ι → Qa X V3} (q b79 : C(X, Y)) {A : Set Y}
    (he : j3 e (q ⁻¹' A)) (hA : IsClosed A)
    (cW : frontier (q ⁻¹' A) = q ⁻¹' frontier A)
    {D : Set X} (hD : IsClosed D) (heq : EqOn b79 q Dᶜ)
    (kO : Disjoint (b79 ⁻¹' frontier A) D) :
    j3 e (b79 ⁻¹' A) ∧ frontier (b79 ⁻¹' A) = b79 ⁻¹' frontier A := by
  have bjJ : frontier (b79 ⁻¹' A) = b79 ⁻¹' frontier A := by
    apply Subset.antisymm (b79.continuous.frontier_preimage_subset A)
    intro x hx
    have hxD : x ∉ D := fun h => Set.disjoint_left.mp kO hx h
    have ajL : x ∈ frontier (q ⁻¹' A) := by
      rw [cW]
      change q x ∈ frontier A
      rw [← heq hxD]
      exact hx
    have aUm : x ∈ b79 ⁻¹' A :=
      hA.frontier_subset hx
    apply (mem_frontier_iff_notMem_interior aUm).mpr
    intro hi
    have hlocal : (b79 ⁻¹' A) =ᶠ[𝓝 x] (q ⁻¹' A) := by
      filter_upwards [hD.isOpen_compl.mem_nhds hxD] with y hy
      change (b79 y ∈ A) = (q y ∈ A)
      rw [heq hy]
    exact Set.disjoint_left.mp disjoint_interior_frontier (hlocal.mem_interior hi) ajL
  refine ⟨⟨he.cover, he.compatible, hA.preimage b79.continuous, ?_⟩, bjJ⟩
  intro x hx
  have cD9 := bjJ.subset hx
  have hxD : x ∉ D := fun h => Set.disjoint_left.mp kO cD9 h
  have ajL : x ∈ frontier (q ⁻¹' A) := by
    rw [cW]
    change q x ∈ frontier A
    rw [← heq hxD]
    exact cD9
  obtain ⟨ell, v, B, hv, hxB, hzero, hPL, kF⟩ := he.halfspace x ajL
  let C := B.restrOpen Dᶜ hD.isOpen_compl
  refine ⟨ell, v, C, hv, ⟨hxB, hxD⟩, hzero, ?_, ?_⟩
  · intro i
    exact (e i).blG B (hPL i) hD.isOpen_compl
  · intro y hy
    change b79 y ∈ A ↔ 0 ≤ ell (B y)
    rw [heq hy.2]
    exact kF y hy.1
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.ash
open dO.Annuli aDv
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem acDv {s : Set E} {a b : E}
    (hs : c8 ℝ s {a, b}) (L : E →ₗ[ℝ] ℝ)
    (hL : ∀ x ∈ s, L x = 1) :
    c8 (ℝ × ℝ) (convexJoin ℝ {0} s)
      (s ∪ convexJoin ℝ {0} ({a, b} : Set E)) := by
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  have huv : u ≠ v := by simp [u, v]
  have hbase : c8 ℝ (segment ℝ u v) {u, v} := by
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using
      bNe zero_lt_one (ContinuousAffineMap.lineMap u v)
        (AffineMap.lineMap_injective ℝ huv).injOn
  have hpair : convexJoin ℝ {(0 : ℝ × ℝ)} ({u, v} : Set (ℝ × ℝ)) =
      segment ℝ 0 u ∪ segment ℝ 0 v := by simp [convexJoin_singleton_left]
  have hrange : range atV = ({0, u, v} : Set (ℝ × ℝ)) := by
    ext x
    simp [atV, u, v, Prod.zero_eq_mk, or_comm, or_left_comm]
  have oq : c8 (ℝ × ℝ) (convexJoin ℝ {0} (segment ℝ u v))
      (segment ℝ u v ∪ convexJoin ℝ {0} ({u, v} : Set (ℝ × ℝ))) := by
    have ht := acDw atV ciL
    rw [hrange] at ht
    rw [convexJoin_singleton_segment, hpair]
    convert ht using 1
    ext x
    change (x ∈ segment ℝ u v ∨ x ∈ segment ℝ 0 u ∨ x ∈ segment ℝ 0 v) ↔
      (x ∈ segment ℝ 0 u ∨ x ∈ segment ℝ u v) ∨ x ∈ segment ℝ v 0
    rw [segment_symm ℝ v 0]
    tauto
  obtain ⟨e, he, heb⟩ := hs.buh hbase
  let M : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hM (x : ℝ × ℝ) (hx : x ∈ segment ℝ u v) : M x = 1 := by
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    simp [M, u, v, AffineMap.lineMap_apply_module]
  have hne : s.Nonempty := ⟨a, hs.1 (by simp)⟩
  obtain ⟨H, hH, hHr⟩ := he.rDx hne L M hL hM
  have hbd : s ∪ convexJoin ℝ {0} ({a, b} : Set E) ⊆ convexJoin ℝ {0} s :=
    union_subset (subset_convexJoin_right (singleton_nonempty 0))
      (convexJoin_mono_right hs.1)
  apply oq.bnm hbd H hH
  intro x
  obtain ⟨y, hy, r, hr, hxy⟩ := (aTU s _).mp x.property
  have hvalue : (H x : ℝ × ℝ) = r • (e ⟨y, hy⟩ : ℝ × ℝ) := by
    have hx : x = ⟨r • y, (aTU s _).mpr ⟨y, hy, r, hr, rfl⟩⟩ :=
      Subtype.ext hxy
    rw [hx]
    exact hHr ⟨y, hy⟩ r hr
  rw [hvalue, hxy, L.i3q hs.1 (by simp) hL hy hr,
    M.i3q hbase.1 (by simp) hM (e ⟨y, hy⟩).property hr,
    heb ⟨y, hy⟩]
theorem acDx {A : Set E} {a b : E}
    (hA : c8 ℝ A {a, b}) :
    c8 (ℝ × ℝ) (aU5 true A)
      ((A ×ˢ {(0 : ℝ)}) ∪ aU5 true ({a, b} : Set E)) := by
  have hlift := hA.affine_image (bQ5 : E →ᴬ[ℝ] E × ℝ)
    (fun x _ y _ h ↦ congrArg Prod.fst h)
  have oW (x : E × ℝ) (hx : x ∈ bQ5 '' A) :
      (LinearMap.snd ℝ E ℝ) x = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    rfl
  rw [image_pair] at hlift
  have hcone := acDv hlift (LinearMap.snd ℝ E ℝ) oW
  have hcap := hcone.affine_image (dur true) (mVB true).injOn
  have hbase : dur true '' (bQ5 '' A) = A ×ˢ {(0 : ℝ)} := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨hy, by simp [dur, a6a, bQ5]⟩
    · rintro ⟨hx, hx0⟩
      refine ⟨bQ5 x.1, mem_image_of_mem _ hx, ?_⟩
      apply Prod.ext
      · rfl
      · simpa [dur, a6a, bQ5] using hx0.symm
  simpa only [aU5, gU2, image_union, hbase, image_pair] using hcap
omit [FiniteDimensional ℝ E] in
theorem dvJ (A : Set E) (z : E × ℝ) :
    z ∈ aU5 true A ↔
      ∃ a ∈ A, ∃ t ∈ Icc (0 : ℝ) 1, z = d0N a t := by
  simp only [eDu, a6a, if_true, one_mul, i3a]
omit [FiniteDimensional ℝ E] in
theorem ktp (A B : Set E) :
    aU5 true (A ∪ B) = aU5 true A ∪ aU5 true B := by
  ext z
  simp only [dvJ, mem_union]
  constructor
  · rintro ⟨a, ha | ha, t, ht, hzt⟩
    · exact Or.inl ⟨a, ha, t, ht, hzt⟩
    · exact Or.inr ⟨a, ha, t, ht, hzt⟩
  · rintro (⟨a, ha, t, ht, hzt⟩ | ⟨a, ha, t, ht, hzt⟩)
    · exact ⟨a, Or.inl ha, t, ht, hzt⟩
    · exact ⟨a, Or.inr ha, t, ht, hzt⟩
omit [FiniteDimensional ℝ E] in
theorem gZM (a : E) :
    aU5 true ({a} : Set E) = d0N a '' Icc (0 : ℝ) 1 := by
  ext z
  simp only [dvJ, mem_singleton_iff, exists_eq_left, mem_image]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ eq_comm
omit [FiniteDimensional ℝ E] in
theorem rDy (A B : Set E) (hA : A.Nonempty) (hB : B.Nonempty) :
    aU5 true A ∩ aU5 true B =
      {(0, 1)} ∪ aU5 true (A ∩ B) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a, ha, u, hu, hzu⟩ := (dvJ A z).mp hz.1
    obtain ⟨b, hb, v, hv, hzv⟩ := (dvJ B z).mp hz.2
    obtain ⟨huv, hzero | hab⟩ := (rCX a b u v).mp (hzu.symm.trans hzv)
    · left
      simpa only [mem_singleton_iff, hzero, i3a, zero_smul, sub_zero] using hzu
    · right
      exact (dvJ (A ∩ B) z).mpr ⟨a, ⟨ha, hab.symm ▸ hb⟩, u, hu, hzu⟩
  · intro z hz
    rcases hz with hz | hz
    · have hz' : z = (0, 1) := hz
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      exact ⟨(dvJ A z).mpr ⟨a, ha, 0, by simp, by simp [hz']⟩,
        (dvJ B z).mpr ⟨b, hb, 0, by simp, by simp [hz']⟩⟩
    · obtain ⟨a, ha, t, ht, hzt⟩ := (dvJ (A ∩ B) z).mp hz
      exact ⟨(dvJ A z).mpr ⟨a, ha.1, t, ht, hzt⟩,
        (dvJ B z).mpr ⟨a, ha.2, t, ht, hzt⟩⟩
omit [FiniteDimensional ℝ E] in
theorem acDy {A B : Set E} {a : E} (h : A ∩ B = {a}) :
    aU5 true A ∩ aU5 true B =
      d0N a '' Icc (0 : ℝ) 1 := by
  have ha : a ∈ A ∩ B := h.symm ▸ (mem_singleton a)
  rw [rDy A B ⟨a, ha.1⟩ ⟨a, ha.2⟩, h, gZM]
  apply union_eq_right.mpr
  rintro z rfl
  exact ⟨0, by simp, by simp⟩
omit [FiniteDimensional ℝ E] in
theorem rDz {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : Disjoint A B) :
    aU5 true A ∩ aU5 true B = {(0, 1)} := by
  rw [rDy A B hA hB, h.inter_eq]
  have he : aU5 true (∅ : Set E) = ∅ := by
    ext z
    simp [dvJ]
  rw [he, union_empty]
theorem acDz {A : Set E} {a b : E}
    (hA : c8 ℝ A {a, b}) :
    c8 (ℝ × ℝ) (aU5 true A)
      ((A ×ˢ {(0 : ℝ)}) ∪
        (d0N a '' Icc (0 : ℝ) 1 ∪ d0N b '' Icc (0 : ℝ) 1)) := by
  have hp : ({a, b} : Set E) = {a} ∪ {b} := by ext z; simp [or_comm]
  have h := acDx hA
  rwa [hp, ktp, gZM, gZM] at h
end PoincareMT.aY.ash
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  [Fintype K.aaB.faces]
theorem gZA
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    (v : K.vertices) (hv : v ∈ e.val) :
    cNa K e ∩ segment ℝ (aRC K e).val v.val =
        segment ℝ (aRC K e).val (aK5 K e v) ∧
      cdD K e ∩ segment ℝ (aRC K e).val v.val =
        {aK5 K e v} := by
  have hadj := (fyT K e v hv).symm
  have n8 : ({(aRC K e).val, (cdB K v).val} :
      Finset E) ∈ K.aaB.faces := by
    have hf := hadj.2
    change (({aRC K e, cdB K v} :
      Finset K.aaB.vertices).map (Function.Embedding.subtype _)) ∈
      K.aaB.faces at hf
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype] using hf
  have h := (K.aaB.qQn
    {aRC K e} (aRC K e) (cdB K v)
    hadj.ne n8 (by simp) (by simpa using Ne.symm hadj.ne)).2
  simpa only [K.aaB.iRY,
    K.aaB.mRZ, dKt,
    cNa, cdD, aK5, Finset.pair_comm] using h
private theorem rD7 (a b : E) {u v : ℝ} (huv : u ≤ v) :
    segment ℝ (AffineMap.lineMap a b u) (AffineMap.lineMap a b v) =
      AffineMap.lineMap a b '' Icc u v := by
  rw [← image_segment ℝ (AffineMap.lineMap a b), segment_eq_Icc huv]
theorem ngR
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    buD K e a b =
      segment ℝ (aRC K e).val (aK5 K e a) ∪
        segment ℝ (aRC K e).val (aK5 K e b) := by
  rw [nha K e heq, gZz K e heq,
    ktg K e heq, kti K e heq,
    segment_symm ℝ (AffineMap.lineMap a.val b.val (1 / 2 : ℝ)),
    rD7 _ _ (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
    rD7 _ _ (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4), ← image_union]
  congr 1
  ext t
  simp only [mem_Icc, mem_union]
  constructor
  · intro ht
    by_cases h : t ≤ 1 / 2
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨by linarith, ht.2⟩
  · rintro (ht | ht) <;> constructor <;> linarith [ht.1, ht.2]
theorem rDa
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    buD K e a b ⊆ cNa K e := by
  rw [ngR K e heq]
  apply union_subset
  · exact ((gZA K e a (by simp [heq])).1.symm.subset).trans
      inter_subset_left
  · exact ((gZA K e b (by simp [heq])).1.symm.subset).trans
      inter_subset_left
theorem rD8
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (heq : e.val = {a, b}) :
    buD K e a b ∩ cdD K e =
      {aK5 K e a, aK5 K e b} := by
  have ha := gZA K e a (by simp [heq])
  have hb := gZA K e b (by simp [heq])
  apply Subset.antisymm
  · rintro x ⟨hx, hr⟩
    rw [ngR K e heq] at hx
    rcases hx with hx | hx
    · exact Or.inl (ha.2.subset ⟨hr, (ha.1.symm.subset hx).2⟩)
    · exact Or.inr (hb.2.subset ⟨hr, (hb.1.symm.subset hx).2⟩)
  · intro x hx
    rcases hx with rfl | hx
    · have ha' := fyU K e a (by simp [heq])
        (eES K e a (by simp [heq]))
      exact ⟨left_mem_segment ℝ _ _, ha'⟩
    · have hx' : _ = aK5 K e b := hx
      rw [hx']
      have hb' := fyU K e b (by simp [heq])
        (eES K e b (by simp [heq]))
      exact ⟨right_mem_segment ℝ _ _, hb'⟩
theorem acDu
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (e : Edge K.lJ.toPreAbstractSimplicialComplex)
    {a b : K.vertices} (hab : a ≠ b) (heq : e.val = {a, b}) :
    ∃ U V d₀ d₁ : Set E,
      c8 ℝ U {aK5 K e a, aK5 K e b} ∧
      c8 ℝ V {aK5 K e a, aK5 K e b} ∧
      U ∪ V = cdD K e ∧
      U ∩ V = {aK5 K e a, aK5 K e b} ∧
      c8 (ℝ × ℝ) d₀ (U ∪ buD K e a b) ∧
      c8 (ℝ × ℝ) d₁ (buD K e a b ∪ V) ∧
      d₀ ∪ d₁ = cNa K e ∧ d₀ ∩ d₁ = buD K e a b ∧
      d₀ ∩ cdD K e = U ∧ d₁ ∩ cdD K e = V := by
  have hd := acCo K hpure k9 abz e
  have hW := rDg K e hab heq
  have hne := i3f K e e a b (by simp [heq]) (by simp [heq]) (Or.inr hab)
  have ha := fyU K e a (by simp [heq])
    (eES K e a (by simp [heq]))
  have hb := fyU K e b (by simp [heq])
    (eES K e b (by simp [heq]))
  obtain ⟨U, V, hU, hV, hUV, hinter⟩ := hd.b3g ha hb hne
  have kZ : buD K e a b \ {aK5 K e a, aK5 K e b} ⊆
      cNa K e \ cdD K e := by
    intro x hx
    exact ⟨rDa K e heq hx.1,
      fun hr ↦ hx.2 ((rD8 K e heq).subset ⟨hx.1, hr⟩)⟩
  obtain ⟨d₀, d₁, hd₀, hd₁, oL, agh, bjM, bKd⟩ :=
    hd.ciP hU hV hW hne hinter.subset hUV kZ
  exact ⟨U, V, d₀, d₁, hU, hV, hUV, hinter, hd₀, hd₁, oL, agh, bjM, bKd⟩
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem e5h {D T : Set P2} (hDT : D ⊆ T)
    (H : P2 ≃ₜ P2) (hfix : ∀ x, x ∉ interior D → H x = x) (x : P2) :
    x ∈ T ↔ H x ∈ T := by
  have hmaps : MapsTo H D D := by
    intro y hy
    by_contra hn
    have he : H y = y := H.injective (hfix (H y) (fun hi => hn (interior_subset hi)))
    exact hn (he.symm ▸ hy)
  by_cases hx : x ∈ D
  · exact ⟨fun _ => hDT (hmaps hx), fun _ => hDT hx⟩
  · rw [hfix x (fun hi => hx (interior_subset hi))]
theorem rvK
    {D : Set P2} {a b c : ℝ} (oT : b - a < 32)
    (hD : D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (H : P2 ≃ₜ P2) (hfix : ∀ y, y ∉ interior D → H y = y)
    (A : Ann ≃ₜ Ann)
    (hoff : ∀ x : Ann, (x : P2) ∉ interior (aXF c '' D) → A x = x)
    (hact : ∀ (x : Ann) (y : P2), y ∈ D → (x : P2) = aXF c y →
      (A x : P2) = aXF c (H y))
    (x : Ann) (y : P2) (hy : y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (hxy : (x : P2) = aXF c y) :
    (A x : P2) = aXF c (H y) := by
  by_cases hyD : y ∈ D
  · exact hact x y hyD hxy
  · have hout : (x : P2) ∉ aXF c '' D := by
      rintro ⟨z, hz, heq⟩
      have hzy := (rvB c oT) (hD hz) hy (heq.trans hxy)
      exact hyD (hzy ▸ hz)
    rw [hoff x (fun hi => hout (interior_subset hi)), hfix y (fun hi => hyD (interior_subset hi))]
    exact hxy
theorem ncQ
    {D E : Set P2} {a b c : ℝ} (oT : b - a < 32)
    (hD : D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (hE : E ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (H J : P2 ≃ₜ P2)
    (hfix : ∀ y, y ∉ interior D → H y = y)
    (c55 : ∀ y, y ∉ interior E → J y = y)
    (A B : Ann ≃ₜ Ann)
    (hoff : ∀ x : Ann, (x : P2) ∉ interior (aXF c '' D) → A x = x)
    (kq2 : ∀ x : Ann, (x : P2) ∉ interior (aXF c '' E) → B x = x)
    (hact : ∀ (x : Ann) (y : P2), y ∈ D → (x : P2) = aXF c y →
      (A x : P2) = aXF c (H y))
    (kq3 : ∀ (x : Ann) (y : P2), y ∈ E → (x : P2) = aXF c y →
      (B x : P2) = aXF c (J y))
    (x : Ann) (y : P2) (hy : y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (hxy : (x : P2) = aXF c y) :
    (B (A x) : P2) = aXF c (J (H y)) :=
  rvK oT hE J c55 B kq2 kq3 (A x) (H y)
    ((e5h hD H hfix y).mp hy)
    (rvK oT hD H hfix A hoff hact x y hy hxy)
theorem acft
    {D E : Set P2} {a b c : ℝ} (oT : b - a < 32) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hD : D ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (hE : E ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b)
    (H J : P2 ≃ₜ P2)
    (hfix : ∀ y, y ∉ interior D → H y = y)
    (c55 : ∀ y, y ∉ interior E → J y = y)
    (A B : Ann ≃ₜ Ann)
    (hoff : ∀ x : Ann, (x : P2) ∉ interior (aXF c '' D) → A x = x)
    (kq2 : ∀ x : Ann, (x : P2) ∉ interior (aXF c '' E) → B x = x)
    (hact : ∀ (x : Ann) (y : P2), y ∈ D → (x : P2) = aXF c y →
      (A x : P2) = aXF c (H y))
    (kq3 : ∀ (x : Ann) (y : P2), y ∈ E → (x : P2) = aXF c y →
      (B x : P2) = aXF c (J y))
    (x : Ann) (r : P2) (hr : r.2 ∈ Icc (-1 : ℝ) 1)
    (hxr : (x : P2) = aen 8 (by norm_num) ((r.1 : Circle), r.2)) :
    B (A x) ∈ range (fun t : I => axd (t, (c : Circle))) ↔
      ∃ k : ℤ, (J (H (r.2, r.1 - (c + 32 * (k : ℝ))))).2 = 0 := by
  let T := Icc (-1 : ℝ) 1 ×ˢ Icc a b
  have ju (y : P2) (hy : y.1 ∈ Icc (-1 : ℝ) 1) :
      (J (H y)).1 ∈ Icc (-1 : ℝ) 1 := by
    exact (e5h (fun z hz => (hE hz).1) J c55 (H y)).mp
      ((e5h (fun z hz => (hD hz).1) H hfix y).mp hy)
  have hmem (y : P2) : y ∈ T ↔ J (H y) ∈ T :=
    (e5h hD H hfix y).trans (e5h hE J c55 (H y))
  have u7 (t : I) :
      (axd (t, (c : Circle)) : P2) =
        aXF c (2 * (t : ℝ) - 1, 0) := by
    rw [cWT]
    change aen 8 (by norm_num) ((c : Circle), 2 * (t : ℝ) - 1) =
      aen 8 (by norm_num) (((c + 0 : ℝ) : Circle), 2 * (t : ℝ) - 1)
    rw [add_zero]
  have aAt (k : ℤ) : (x : P2) =
      aXF c (r.2, r.1 - (c + 32 * (k : ℝ))) := by
    have hp : ((32 * (k : ℝ) : ℝ) : Circle) = 0 :=
      (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨k, by simp [zsmul_eq_mul]; ring⟩
    rw [hxr]
    change aen 8 (by norm_num) ((r.1 : Circle), r.2) =
      aen 8 (by norm_num) (((c + (r.1 - (c + 32 * (k : ℝ))) : ℝ) : Circle), r.2)
    rw [show c + (r.1 - (c + 32 * (k : ℝ))) = r.1 - 32 * (k : ℝ) by ring,
      AddCircle.coe_sub, hp, sub_zero]
  constructor
  · rintro ⟨t, ht⟩
    let y : P2 := (2 * (t : ℝ) - 1, 0)
    have hy : y ∈ T := ⟨⟨by dsimp [y]; linarith [t.property.1],
      by dsimp [y]; linarith [t.property.2]⟩, ha, hb⟩
    let z := H.symm (J.symm y)
    have hz : z ∈ T := (hmem z).mpr (by simpa [z] using hy)
    have egC : aXF c z ∈ Ann := by
      apply arO.mpr
      change depth 8 (aen 8 (by norm_num) (((c + z.2 : ℝ) : Circle), z.1)) ∈ _
      rw [bpu (by norm_num) (by have hh := abs_le.mpr hz.1; linarith)]
      exact hz.1
    let zA : Ann := ⟨aXF c z, egC⟩
    have aap : B (A zA) = B (A x) := by
      apply Subtype.ext
      rw [ncQ oT hD hE H J hfix c55 A B hoff kq2 hact kq3
        zA z hz rfl]
      simp only [z, Homeomorph.apply_symm_apply]
      exact (u7 t).symm.trans (congrArg Subtype.val ht)
    have hzx : aXF c z = (x : P2) :=
      congrArg Subtype.val (A.injective (B.injective aap))
    obtain ⟨k, hk⟩ := (ace3 c hr hz.1).mp
      ((aAt 0).symm.trans hzx.symm)
    have hzk : z = (r.2, r.1 - (c + 32 * (k : ℝ))) := by
      apply Prod.ext
      · have hh := congrArg Prod.fst hk
        change r.2 = z.1 + 0 at hh
        linarith
      · have hh := congrArg Prod.snd hk
        change r.1 - (c + 32 * (0 : ℤ)) = z.2 + 32 * (k : ℝ) at hh
        norm_num at hh
        linarith
    refine ⟨k, ?_⟩
    rw [← hzk]
    simp [z, y]
  · rintro ⟨k, hk⟩
    let z : P2 := (r.2, r.1 - (c + 32 * (k : ℝ)))
    have hm : J (H z) ∈ T := ⟨ju z hr, by rw [hk]; exact ⟨ha, hb⟩⟩
    have hz := (hmem z).mpr hm
    let t : I := ⟨((J (H z)).1 + 1) / 2, by constructor <;> linarith [hm.1.1, hm.1.2]⟩
    refine ⟨t, Subtype.ext ?_⟩
    rw [u7, ncQ oT hD hE H J hfix c55 A B hoff kq2 hact kq3
      x z hz (aAt k)]
    congr 1
    apply Prod.ext
    · change 2 * (((J (H z)).1 + 1) / 2) - 1 = (J (H z)).1
      ring
    · exact hk.symm
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem ncK (t : I) (z : Circle) :
    depth 8 (axd (t, z) : P2) = 2 * (t : ℝ) - 1 := by
  rw [cWT]
  exact bpu (by norm_num)
    (by have hh : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr
          ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
        linarith) z
theorem ace5 (n : ℤ) (x : Ann)
    (hx : depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1) :
    b3P n x = x := by
  rcases hx with hx | hx
  · obtain ⟨z, rfl⟩ := (beC false).symm.subset hx
    exact kq0 n false z
  · obtain ⟨z, rfl⟩ := (beC true).symm.subset hx
    exact kq0 n true z
theorem ace6 (n : ℤ) (x : Ann) :
    b3P n x ∈ range aU1 ↔ x ∈ range aU1 := by
  conv_lhs => rw [← rvD n]
  exact (b3P n).injective.mem_set_image
theorem ace7 (n : ℤ) (x : Ann) :
    depth 8 (b3P n x : P2) = depth 8 (x : P2) := by
  obtain ⟨⟨t, z⟩, rfl⟩ := axd.surjective x
  rw [kq1, ncK, ncK]
noncomputable def cdy (G : Ann ≃ₜ Ann) : C(I, Ann) :=
  ⟨fun t => G (axd (t, 0)), by fun_prop⟩
theorem rvE
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (hfix : ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → G x = x) :
    ∃ f : ℝ → P2, fF f (Icc (0 : ℝ) 1) ∧
      (∀ t : I, f t = (cdy G t : P2)) ∧
      Function.Injective (cdy G) ∧
      cdy G 0 = ab3 false 0 ∧
      cdy G 1 = ab3 true 0 ∧
      ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
        depth 8 (cdy G t : P2) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨a, ha, _, hav, _, _⟩ := ace8 0
  have rvF (t : I) : a t = (axd (t, 0) : P2) := by
    rw [hav, kq1]
    simp only [Int.cast_zero, mul_zero, zero_mul, AddCircle.coe_zero, add_zero]
  obtain ⟨g, hg, hgv⟩ := hG
  have ncL : MapsTo a (Icc (0 : ℝ) 1) Ann := by
    intro t ht
    rw [rvF ⟨t, ht⟩]
    exact (axd (⟨t, ht⟩, 0)).property
  refine ⟨g ∘ a, hg.comp ha ncL, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change g (a t) = _
    rw [rvF, ← hgv]
    rfl
  · intro s t h
    exact congrArg Prod.fst (axd.injective (G.injective h))
  · change G (axd (0, 0)) = _
    rw [dtM, hfix _ (Or.inl (bcZ false 0))]
  · change G (axd (1, 0)) = _
    rw [dJ6, hfix _ (Or.inr (bcZ true 0))]
  · intro t ht
    have hb := arO.mp (cdy G t).property
    have hne : depth 8 (cdy G t : P2) ≠ -1 ∧
        depth 8 (cdy G t : P2) ≠ 1 := by
      constructor <;> intro h
      all_goals
        have hy := hfix (cdy G t) (by first | exact Or.inl h | exact Or.inr h)
        have heq : axd (t, 0) = cdy G t :=
          G.injective hy.symm
        have hd := congrArg (fun x : Ann => depth 8 (x : P2)) heq
        rw [ncK, h] at hd
        linarith [ht.1, ht.2]
    exact ⟨lt_of_le_of_ne hb.1 hne.1.symm, lt_of_le_of_ne hb.2 hne.2⟩
theorem ace9 (G : Ann ≃ₜ Ann) (n : ℤ) (S : Set Ann) :
    (G.trans (b3P n)) '' S = range aU1 ↔
      G '' S = range aU1 := by
  change (fun x => b3P n (G x)) '' S = range aU1 ↔ _
  rw [← image_image (b3P n) G S]
  conv_lhs => rhs; rw [← rvD n]
  exact (b3P n).injective.image_injective.eq_iff
theorem acel
    (G : Ann ≃ₜ Ann) (hG : G.f8)
    (hfix : ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → G x = x) :
    ∃ n : ℤ,
      let G' := G.trans (b3P (-n))
      G'.f8 ∧ G'.symm.f8 ∧
      (∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → G' x = x) ∧
      (∀ x : Ann, G' x ∈ range aU1 ↔ G x ∈ range aU1) ∧
      (∀ S : Set Ann, G' '' S = range aU1 ↔ G '' S = range aU1) ∧
      ∃ f r : ℝ → P2,
        fF f (Icc (0 : ℝ) 1) ∧
        (∀ t : I, f t = (cdy G' t : P2)) ∧
        Function.Injective (cdy G') ∧
        cdy G' 0 = ab3 false 0 ∧
        cdy G' 1 = ab3 true 0 ∧
        (∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
          depth 8 (cdy G' t : P2) ∈ Ioo (-1 : ℝ) 1) ∧
        fF r (Icc 0 1) ∧ InjOn r (Icc 0 1) ∧
        r 0 = (0, -1) ∧ r 1 = (0, 1) ∧
        (∀ t : I, (r t).2 = depth 8 (cdy G' t : P2)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1) ∧
        (∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) =
          (cdy G' t : P2)) ∧
        ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
          ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0 := by
  obtain ⟨f, hf, hfv, hinj, hzero, hone, kZ⟩ :=
    rvE G hG hfix
  obtain ⟨n, r, hr, hi, hr0, hr1, ahb, r8, aXZ⟩ :=
    acfa (cdy G) hinj f hf hfv hzero hone
  let G' := G.trans (b3P (-n))
  have hG' : G'.f8 := hG.trans (rvG (-n))
  have cYt (x : Ann) (hx : depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1) : G' x = x := by
    change b3P (-n) (G x) = x
    rw [hfix x hx]
    exact ace5 (-n) x hx
  obtain ⟨f', hf', hfv', hinj', hzero', ilx, a3J⟩ :=
    rvE G' hG' cYt
  have ncM (t : I) : (r t).2 = depth 8 (cdy G' t : P2) :=
    (ahb t).trans (ace7 (-n) (cdy G t)).symm
  refine ⟨n, hG', hG'.symm, cYt, fun x => ace6 (-n) (G x),
    ace9 G (-n), f', r,
    hf', hfv', hinj', hzero', ilx, a3J, hr, hi, hr0, hr1, ncM, ?_, ?_, r8, ?_⟩
  · intro t ht
    rw [ncM ⟨t, ht⟩]
    exact arO.mp (cdy G' ⟨t, ht⟩).property
  · intro t ht
    rw [ncM ⟨t, ht.1.le, ht.2.le⟩]
    exact a3J ⟨t, ht.1.le, ht.2.le⟩ ht
  · intro s t hs ht k heq
    obtain ⟨hst, hk⟩ := aXZ ⟨s, hs⟩ ⟨t, ht⟩ k heq
    exact ⟨congrArg (fun u : I => (u : ℝ)) hst, hk⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
def eEH (gamma : C(I, Ann)) : Prop :=
  ∃ (H : I → Ann ≃ₜ Ann) (F Fi : (ℝ × P2) → P2),
    H 0 = Homeomorph.refl Ann ∧
    (∀ t : I, ∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → H t x = x) ∧
    Qg (fun z : I × Ann => H z.1 z.2) ∧
    Qg (fun z : I × Ann => (H z.1).symm z.2) ∧
    fF F (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
    fF Fi (Icc (0 : ℝ) 1 ×ˢ Ann) ∧
    (∀ t : I, ∀ x : Ann, F ((t : ℝ), x) = (H t x : P2)) ∧
    (∀ t : I, ∀ x : Ann, Fi ((t : ℝ), x) = ((H t).symm x : P2)) ∧
    ∀ x : Ann, x ∈ range gamma ↔ H 1 x ∈ range (fun t : I => axd (t, 0))
theorem acfY
    (gamma : C(I, Ann)) {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (hr0 : r 0 = (0, -1)) (hr1 : r 1 = (0, 1))
    (r8 : ∀ t : I, aen 8 (by norm_num) (((r t).1 : Circle), (r t).2) = gamma t)
    (ju : ∀ t : I, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    {a b : ℝ} (oT : b - a < 32) (hangle : ∀ t : I, (r t).1 ∈ Icc a b) :
    eEH gamma := by
  let s : ℝ → P2 := Prod.swap ∘ r
  have hs : fF s (Icc 0 1) := hr.postcomp
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousAffineEquiv.toContinuousAffineMap
  have hsi : InjOn s (Icc 0 1) := Prod.swap_injective.injOn.comp hi (mapsTo_univ _ _)
  have hs0 : s 0 = ((-1, 0) : P2) := by simp [s, hr0]
  have hs1 : s 1 = ((1, 0) : P2) := by simp [s, hr1]
  let W := s '' Icc (0 : ℝ) 1
  have hW : c8 ℝ W {((-1, 0) : P2), (1, 0)} := by
    simpa only [image_pair, hs0, hs1] using
      (aa2 zero_lt_one).image hs hsi
  have aa9 : W ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc a b := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨ju ⟨t, ht⟩, hangle ⟨t, ht⟩⟩
  have hWi : W \ {((-1, 0) : P2), (1, 0)} ⊆ Ioo (-1 : ℝ) 1 ×ˢ univ := by
    rintro x ⟨⟨t, ht, rfl⟩, hn⟩
    have ht0 : t ≠ 0 := by intro h; apply hn; simp [h, hs0]
    have ht1 : t ≠ 1 := by intro h; apply hn; simp [h, hs1]
    exact ⟨kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩, mem_univ _⟩
  obtain ⟨H, F, Fi, hzero, nT, hc, hci, hF, hFi, hFv, b3O, hmem⟩ :=
    acf6 hW oT aa9 hWi
  have himage : bjU '' W = range (fun t : I => (gamma t : P2)) := by
    apply Subset.antisymm
    · rintro x ⟨y, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨⟨t, ht⟩, (r8 ⟨t, ht⟩).symm⟩
    · rintro x ⟨t, rfl⟩
      exact ⟨s t, mem_image_of_mem s t.property, r8 t⟩
  refine ⟨H, F, Fi, hzero, nT, hc, hci, hF, hFi, hFv, b3O, ?_⟩
  intro x
  have h := hmem x
  rw [himage, rvY] at h
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := h.mp (mem_range_self t)
    exact ⟨u, Subtype.ext hu⟩
  · rintro ⟨t, ht⟩
    obtain ⟨u, hu⟩ := h.mpr ⟨t, congrArg Subtype.val ht⟩
    exact ⟨u, Subtype.ext hu⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem i1O {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (c d : ℝ) :
    {k : ℤ | ∃ t ∈ Icc (0 : ℝ) 1,
      (r t).1 - (c + 32 * (k : ℝ)) ∈ Icc 0 d}.Finite := by
  have hc := isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn hr.continuousOn)
  obtain ⟨lo, hlo⟩ := hc.bddBelow
  obtain ⟨hi, hhi⟩ := hc.bddAbove
  apply (finite_Icc (⌊(lo - c - d) / 32⌋ : ℤ) (⌈(hi - c) / 32⌉ : ℤ)).subset
  rintro k ⟨t, ht, htk⟩
  have hl := hlo (mem_image_of_mem (fun t => (r t).1) ht)
  have hu := hhi (mem_image_of_mem (fun t => (r t).1) ht)
  have hfl := Int.floor_le ((lo - c - d) / 32)
  have hce := Int.le_ceil ((hi - c) / 32)
  constructor
  · have : ((⌊(lo - c - d) / 32⌋ : ℤ) : ℝ) ≤ (k : ℝ) := by linarith [htk.2]
    exact_mod_cast this
  · have : (k : ℝ) ≤ ((⌈(hi - c) / 32⌉ : ℤ) : ℝ) := by linarith [htk.1]
    exact_mod_cast this
theorem ncZ {r : ℝ → P2}
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    (c : ℝ) {k l : ℤ} (hkl : k ≠ l) :
    Disjoint (aEi r (c + 32 * (k : ℝ)) '' Icc (0 : ℝ) 1)
      (aEi r (c + 32 * (l : ℝ)) '' Icc (0 : ℝ) 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
  have hh := congrArg Prod.fst hts
  have ha := congrArg Prod.snd hts
  have he : r s = r t + (32 * ((k - l : ℤ) : ℝ), 0) := by
    apply Prod.ext
    · change (r s).1 = (r t).1 + 32 * ((k - l : ℤ) : ℝ)
      change (r t).1 - (c + 32 * (l : ℝ)) = (r s).1 - (c + 32 * (k : ℝ)) at ha
      rw [Int.cast_sub]
      linarith
    · simpa only [aEi, Prod.snd_add, add_zero] using hh.symm
  exact hkl (sub_eq_zero.mp (aXZ s t hs ht (k - l) he).2)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem ruX {r : ℝ → V} {c x : ℝ} {j k : ℤ}
    (hj : (aEi r (c + 32 * (j : ℝ)) x).2 = 0)
    (hk : (aEi r (c + 32 * (k : ℝ)) x).2 = 0) : j = k := by
  change (r x).1 - (c + 32 * (j : ℝ)) = 0 at hj
  change (r x).1 - (c + 32 * (k : ℝ)) = 0 at hk
  have he : (j : ℝ) = (k : ℝ) := by linarith
  exact_mod_cast he
theorem ruY
    {r : ℝ → V} {f : ℤ → ℝ → V} {c a b : ℝ} {k : ℤ}
    (ha : (r a).1 = c + 32 * (k : ℝ))
    (hb : (r b).1 = c + 32 * (k : ℝ))
    (bpk : ∀ j : ℤ, j ≠ k → ∀ x ∈ Icc (0 : ℝ) 1,
      f j x = aEi r (c + 32 * (j : ℝ)) x)
    (blA : {x ∈ Icc (0 : ℝ) 1 | (f k x).2 = 0} =
      {x ∈ Icc (0 : ℝ) 1 | (aEi r (c + 32 * (k : ℝ)) x).2 = 0} \ {a, b}) :
    {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (f j x).2 = 0} =
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)} \ {a, b} := by
  have ha0 : (aEi r (c + 32 * (k : ℝ)) a).2 = 0 := by
    change (r a).1 - (c + 32 * (k : ℝ)) = 0
    rw [ha, sub_self]
  have hb0 : (aEi r (c + 32 * (k : ℝ)) b).2 = 0 := by
    change (r b).1 - (c + 32 * (k : ℝ)) = 0
    rw [hb, sub_self]
  ext x
  constructor
  · rintro ⟨hx, j, hj⟩
    by_cases hjk : j = k
    · subst j
      have hh := blA.subset ⟨hx, hj⟩
      exact ⟨⟨hx, k, sub_eq_zero.mp hh.1.2⟩, hh.2⟩
    · have hj0 : (aEi r (c + 32 * (j : ℝ)) x).2 = 0 := by
        rwa [bpk j hjk x hx] at hj
      refine ⟨⟨hx, j, sub_eq_zero.mp hj0⟩, ?_⟩
      rintro (rfl | rfl)
      · exact hjk (ruX hj0 ha0)
      · exact hjk (ruX hj0 hb0)
  · rintro ⟨⟨hx, j, hj⟩, rP⟩
    refine ⟨hx, j, ?_⟩
    have hj0 : (aEi r (c + 32 * (j : ℝ)) x).2 = 0 :=
      sub_eq_zero.mpr hj
    by_cases hjk : j = k
    · subst j
      exact (blA.symm.subset ⟨⟨hx, hj0⟩, rP⟩).2
    · rw [bpk j hjk x hx]
      exact hj0
theorem acdE
    {r : ℝ → V} {f : ℤ → ℝ → V} {c a b : ℝ} {k : ℤ}
    (hab : a ≠ b) (haI : a ∈ Icc (0 : ℝ) 1) (hbI : b ∈ Icc (0 : ℝ) 1)
    (ha : (r a).1 = c + 32 * (k : ℝ))
    (hb : (r b).1 = c + 32 * (k : ℝ))
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.Finite)
    (bpk : ∀ j : ℤ, j ≠ k → ∀ x ∈ Icc (0 : ℝ) 1,
      f j x = aEi r (c + 32 * (j : ℝ)) x)
    (blA : {x ∈ Icc (0 : ℝ) 1 | (f k x).2 = 0} =
      {x ∈ Icc (0 : ℝ) 1 | (aEi r (c + 32 * (k : ℝ)) x).2 = 0} \ {a, b}) :
    {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (f j x).2 = 0}.Finite ∧
    {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (f j x).2 = 0}.ncard + 2 =
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.ncard ∧
    {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (f j x).2 = 0}.ncard <
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.ncard := by
  have he := ruY ha hb bpk blA
  have hsub : ({a, b} : Set ℝ) ⊆
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)} := by
    rintro x (rfl | rfl)
    · exact ⟨haI, k, ha⟩
    · exact ⟨hbI, k, hb⟩
  have hcount := ncard_sdiff_add_ncard_of_subset hsub hfinite
  rw [ncard_pair hab, ← he] at hcount
  refine ⟨?_, hcount, by omega⟩
  rw [he]
  exact hfinite.sdiff
theorem acdF
    {r : ℝ → V} {f : ℤ → ℝ → V} {c a b : ℝ} {k : ℤ}
    (l7 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ j : ℤ, (r x).1 = c + 32 * (j : ℝ) →
      ∃ u v m : ℝ, 0 ≤ u ∧ u < x ∧ x < v ∧ v ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, (r y).1 - (c + 32 * (j : ℝ)) = m * (y - x))
    (bpk : ∀ j : ℤ, j ≠ k → ∀ x ∈ Icc (0 : ℝ) 1,
      f j x = aEi r (c + 32 * (j : ℝ)) x)
    (blA : {x ∈ Icc (0 : ℝ) 1 | (f k x).2 = 0} =
      {x ∈ Icc (0 : ℝ) 1 | (aEi r (c + 32 * (k : ℝ)) x).2 = 0} \ {a, b})
    (hlocal : ∀ x ∈ Icc (0 : ℝ) 1, (f k x).2 = 0 →
      ∃ η : ℝ, 0 < η ∧ ∀ y ∈ Icc (0 : ℝ) 1, |y - x| < η →
        f k y = aEi r (c + 32 * (k : ℝ)) y) :
    ∀ j : ℤ, ∀ x ∈ Icc (0 : ℝ) 1, (f j x).2 = 0 →
      ∃ u v m : ℝ, 0 ≤ u ∧ u < x ∧ x < v ∧ v ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc u v, (f j y).2 = m * (y - x) := by
  intro j
  by_cases hjk : j = k
  · subst j
    apply acdD
      (r := aEi r (c + 32 * (k : ℝ)))
    · exact fun x hx => (blA.subset hx).1
    · intro x hx hz
      exact l7 x hx k (sub_eq_zero.mp hz)
    · exact hlocal
  · intro x hx hz
    have bzu : (r x).1 = c + 32 * (j : ℝ) := by
      rw [bpk j hjk x hx] at hz
      exact sub_eq_zero.mp hz
    obtain ⟨u, v, m, hu, hux, hxv, hv, hm, hf⟩ := l7 x hx j bzu
    refine ⟨u, v, m, hu, hux, hxv, hv, hm, ?_⟩
    intro y hy
    rw [bpk j hjk y ⟨hu.trans hy.1, hy.2.trans hv⟩]
    exact hf y hy
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ Topology unitInterval
namespace PoincareMT.aY.dO
local notation "Ann" => m9 8 1
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem acd4
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (A : Ann ≃ₜ C) (hA : A.f8)
    (hCK : C ⊆ K.space) (hC : IsClosed C)
    (hmark : IsOpen ((Subtype.val : K.space → E) ⁻¹' a6b A))
    (G : I → Ann ≃ₜ Ann) (hc : Qg (fun z : I × Ann => G z.1 z.2))
    (hfix : ∀ t (x : Ann), depth 8 (x : ℝ × ℝ) = -1 ∨
      depth 8 (x : ℝ × ℝ) = 1 → G t x = x)
    (track : (ℝ × (ℝ × ℝ)) → (ℝ × ℝ))
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ Ann))
    (hvalue : ∀ t : I, ∀ x : Ann, track ((t : ℝ), x) = (G t x : ℝ × ℝ)) :
    ∃ g : (ℝ × E) → E,
      fF g (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
      ∀ t : I, ∀ x : K.space, g ((t : ℝ), x) =
        (dvt A hCK hC hmark (G t) (hfix t) x : E) := by
  classical
  obtain ⟨f, hf, hfv⟩ := br8.i1z
    A hA G track bnK hvalue
  let H (t : I) := dvt A hCK hC hmark (G t) (hfix t)
  let g (z : ℝ × E) : E := if hz : z ∈ Icc (0 : ℝ) 1 ×ˢ K.space then
    (H ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩ : E) else 0
  have hgv (t : I) (x : K.space) : g ((t : ℝ), x) = (H t x : E) := by
    simp only [g, dif_pos (show ((t : ℝ), (x : E)) ∈
      Icc (0 : ℝ) 1 ×ˢ K.space from ⟨t.property, x.property⟩)]
  have hg : Qh g (Icc (0 : ℝ) 1 ×ˢ K.space) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let P := Homeomorph.Set.prod (Icc (0 : ℝ) 1) K.space
    have h := continuous_subtype_val.comp
      ((rvg A hCK hC hmark G hc hfix).comp P.continuous)
    exact h.congr (fun z => (hgv ⟨z.1.1, z.2.1⟩ ⟨z.1.2, z.2.2⟩).symm)
  refine ⟨g, br8.ncp K hK hC hf hg ?_ ?_, hgv⟩
  · intro t ht x hx
    rw [hgv ⟨t, ht⟩ ⟨x, hx.1⟩, hfv ⟨t, ht⟩ ⟨x, hx.2⟩]
    have hval : (⟨A (A.symm ⟨x, hx.2⟩), hCK (A (A.symm ⟨x, hx.2⟩)).property⟩ :
        K.space) = ⟨x, hx.1⟩ := by
      apply Subtype.ext
      exact congrArg (fun y : C => (y : E)) (A.apply_symm_apply ⟨x, hx.2⟩)
    exact congrArg Subtype.val (by
      simpa only [hval] using
        gYH A hCK hC hmark (G ⟨t, ht⟩)
          (hfix ⟨t, ht⟩) (A.symm ⟨x, hx.2⟩))
  · intro t ht x hx
    rw [hgv ⟨t, ht⟩ ⟨x, hx.1⟩]
    exact congrArg Subtype.val
      (i1F A hCK hC hmark (G ⟨t, ht⟩)
        (hfix ⟨t, ht⟩) ⟨x, hx.1⟩
        (fun hm => hx.2 (cM3 A hm)))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aGT.accP
    {E V X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc V] [Qd ℝ V]
    [Qb X] [T2Space X]
    {p : ℝ} [Fact (0 < p)] {K : SimplicialComplex ℝ E}
    (M : aGT p K)
    (e : ι → Qa X V) {S : Set X}
    (H : K.space ≃ₜ S) (F : E → X)
    (hF : e5 e F K.space) (aos : ∀ x : K.space, F x = (H x : X))
    {r : ℝ} (hr : 0 < r) (oT : r < p / 2) :
    ∃ (h : (Qf p × Qf p) ≃ₜ S)
      (b : C(Qf p × Icc (-r) r, S))
      (B : Set X) (hBS : B ⊆ S) (A : Ann ≃ₜ B) (j : P2 → X) (N : Set S),
      (∀ z : Square p, h (projection p z) = H (M.map z)) ∧
      IsEmbedding b ∧
      (∀ z, b z = h (z.1, ((p / 2 + (z.2 : ℝ) : ℝ) : Qf p))) ∧
      range (fun z => (b z : X)) = B ∧ Qe B ∧ IsClosed B ∧
      e5 e j Ann ∧ (∀ z : Ann, j z = (A z : X)) ∧
      N = b '' {z | (z.2 : ℝ) ∈ Ioo (-r) r} ∧ IsOpen N ∧
      N ⊆ (Subtype.val : S → X) ⁻¹' B ∧
      (∀ z : Ann, (⟨A z, hBS (A z).property⟩ : S) ∈ N ↔
        -1 < depth 8 (z : P2) ∧ depth 8 (z : P2) < 1) ∧
      (∀ z : Circle, (A (dO.aU1 z) : X) =
        (h (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : Qf p)) : X)) ∧
      ∃ retract : C(S, Qf p), ∀ z, retract (b z) = z.1 := by
  classical
  obtain ⟨h, b, A, hval, hb, atC, hA, _, hopen, p8, hinner, retract, eLm⟩ :=
    M.accE hr oT
  have hAK : range (fun z => (b z : E)) ⊆ K.space := by
    rintro _ ⟨z, rfl⟩
    exact (b z).property
  obtain ⟨a, ha, axv⟩ := hA
  let Q : Ann → S := fun z => H ⟨A z, hAK (A z).property⟩
  have hQi : IsEmbedding Q := H.isEmbedding.comp
    ((IsEmbedding.inclusion hAK).comp A.isEmbedding)
  let q : Ann → X := fun z => (Q z : X)
  have hqi : IsEmbedding q := IsEmbedding.subtypeVal.comp hQi
  let B : Set X := range q
  have hBS : B ⊆ S := by
    rintro _ ⟨z, rfl⟩
    exact (Q z).property
  let A' : Ann ≃ₜ B := hqi.toHomeomorph
  let j : P2 → X := F ∘ a
  have hmap : MapsTo a Ann K.space := by
    intro z hz
    rw [← axv ⟨z, hz⟩]
    exact hAK (A ⟨z, hz⟩).property
  obtain ⟨J, hJ, hJs⟩ := _root_.dO.c4T
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  have hj : e5 e j Ann := by
    rw [← hJs] at ha hmap ⊢
    exact hF.afH J hJ ha hmap
  have aOM (z : Ann) : j z = (A' z : X) := by
    change F (a z) = (H ⟨A z, hAK (A z).property⟩ : X)
    rw [← axv z]
    exact aos ⟨A z, hAK (A z).property⟩
  let b' : C(Qf p × Icc (-r) r, S) :=
    ⟨fun z => H (b z), H.continuous.comp b.continuous⟩
  have hrange : range (fun z => (b' z : X)) = B := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      let y : range (fun w => (b w : E)) := ⟨b z, z, rfl⟩
      refine ⟨A.symm y, ?_⟩
      change (H ⟨A (A.symm y), _⟩ : X) = (H (b z) : X)
      rw [A.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      obtain ⟨w, hw⟩ := (A z).property
      refine ⟨w, ?_⟩
      change (H (b w) : X) = (H ⟨A z, _⟩ : X)
      exact congrArg (fun y : K.space => (H y : X)) (Subtype.ext hw)
  have hcompact : Qe B := by
    rw [← hrange]
    exact isCompact_range (continuous_subtype_val.comp b'.continuous)
  let N : Set S := b' '' {z | (z.2 : ℝ) ∈ Ioo (-r) r}
  have b7c : IsOpen N := by
    have heq : N = H '' (b '' {z | (z.2 : ℝ) ∈ Ioo (-r) r}) :=
      (image_image H b _).symm
    rw [heq]
    exact H.isOpenMap _ hopen
  have bqs : N ⊆ (Subtype.val : S → X) ⁻¹' B := by
    rintro _ ⟨z, _, rfl⟩
    exact hrange.subset ⟨z, rfl⟩
  have accY (z : Ann) : (⟨A' z, hBS (A' z).property⟩ : S) ∈ N ↔
      -1 < depth 8 (z : P2) ∧ depth 8 (z : P2) < 1 := by
    rw [← hinner z]
    constructor
    · rintro ⟨w, hw, heq⟩
      have h := H.injective heq
      exact ⟨w, hw, congrArg Subtype.val h⟩
    · rintro ⟨w, hw, heq⟩
      exact ⟨w, hw, congrArg H (Subtype.ext heq)⟩
  have lP (z : Circle) : (A' (dO.aU1 z) : X) =
      ((h.trans H) (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
        (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : Qf p)) : X) := by
    let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
    let s := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
    have hs : (s : ℝ) ∈ Icc 0 (4 * (8 : ℝ)) :=
      ⟨s.property.1, by simpa only [zero_add] using s.property.2.le⟩
    have hsz : ((s : ℝ) : Circle) = z := AddCircle.coe_equivIco
    have hpoint : dO.aU1 z =
        (⟨aen 8 (by norm_num) (((s : ℝ) : Circle), (0 : ℝ)),
          _root_.dO.ax1 (by norm_num) (by norm_num) _
            ⟨0, by norm_num⟩⟩ : Ann) := by
      apply Subtype.ext
      rw [dO.gSM, hsz]
    have hp0 := p8 (s : ℝ) hs ⟨0, by norm_num⟩
    have jg : (((32 : ℝ)⁻¹ * p * (s : ℝ) : ℝ) : Qf p) =
        AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z := by
      rw [← hsz, AddCircle.homeomorphAddCircle_apply_mk]
      congr 1
      ring
    rw [← hpoint, jg] at hp0
    have hz : (⟨A (dO.aU1 z), hAK (A _).property⟩ : K.space) =
        h (AddCircle.homeomorphAddCircle (4 * (8 : ℝ)) p (by norm_num)
          (Fact.out : (0 : ℝ) < p).ne' z, ((p / 2 : ℝ) : Qf p)) := by
      apply Subtype.ext
      rw [hp0, atC]
      simp
    exact congrArg (fun y : K.space => (H y : X)) hz
  exact ⟨h.trans H, b', B, hBS, A', j, N,
    fun z => congrArg H (hval z), H.isEmbedding.comp hb,
    fun z => congrArg H (atC z), hrange, hcompact, hcompact.isClosed,
    hj, aOM, rfl, b7c, bqs, accY, lP,
    ⟨fun x => retract (H.symm x), retract.continuous.comp H.symm.continuous⟩,
    fun z => by change retract (H.symm (H (b z))) = z.1; rw [H.symm_apply_apply]; exact eLm z⟩
end PoincareMT.aY.aqa
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V0" => (Fin 0 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
theorem br7 : R0 = univ := by
  ext x
  change (dist x.1 0 ≤ 1 ∧ True) ↔ True
  rw [show x.1 = 0 from Subsingleton.elim _ _, dist_self]
  simp
def afz : X0 ≃ₜ H0 where
  toFun z := (⟨z.1, by
    rw [show z.1 = 0 from Subsingleton.elim _ _]
    exact mem_closedBall_self zero_le_one⟩, z.2)
  invFun z := ((z.1 : V0), z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.subtype_mk (fun _ => _)).prodMk continuous_snd
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
theorem gdk (x : R0) :
    afz (x : X0) =
      aoO (Fin 0) (Fin 3) L0 x := rfl
theorem a09 : Qe (univ : Set X0) := by
  simpa only [br7] using
    bDR (Fin 0) (Fin 3) L0
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
theorem abq0 {S : Set V3} (hS : bh0 S) :
    ∃ U V : Set V3, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = Sᶜ ∧ frontier U = S ∧ frontier V = S ∧
      ∀ x ∈ Sᶜ, connectedComponentIn Sᶜ x = U ∨ connectedComponentIn Sᶜ x = V := by
  let : CompactSpace (sphere (0 : V3) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V3) 1)
  let : CompactSpace S := hS.parametrization.compactSpace
  have hcompact : Qe S := isCompact_iff_compactSpace.mpr inferInstance
  let : SimplyConnectedSpace S := hS.dHU.1
  obtain ⟨C, hC, _, H, hbase⟩ := hS.rcM
  exact amA.abq1 hcompact.isClosed hC H hbase
end PoincareMT.aY.bh0
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (ℝ × ℝ)
local notation "W" => (ℝ × V2)
private theorem abFk :
    closure {v : V2 | (3 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 2} =
      {v : V2 | (3 / 2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  · intro v hv
    have hn : 0 < ‖v‖ := by linarith [hv.1]
    let f : ℝ → V2 := fun t => (t / ‖v‖) • v
    have hf : Qg f := (continuous_id.div_const _).smul continuous_const
    have hmaps : MapsTo f (Ioo (3 / 2 : ℝ) 2)
        {v : V2 | (3 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 2} := by
      intro t ht
      have hnorm : ‖f t‖ = t := by
        change ‖(t / ‖v‖) • v‖ = t
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by linarith [ht.1]) hn.le), div_mul_cancel₀ _ hn.ne']
      change (3 / 2 : ℝ) < ‖f t‖ ∧ ‖f t‖ < 2
      rwa [hnorm]
    have hcl : ‖v‖ ∈ closure (Ioo (3 / 2 : ℝ) 2) := by
      rw [closure_Ioo (by norm_num : (3 / 2 : ℝ) ≠ 2)]
      exact hv
    have h := hf.continuousWithinAt.mem_closure hcl hmaps
    simpa only [f, div_self hn.ne', one_smul] using h
theorem fxr :
    aCJ bRd = atW := by
  have hdiff : interior aoP \ bRd =
      Ioo (-1 : ℝ) 1 ×ˢ {v : V2 | (3 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 2} := by
    rw [aoP, interior_prod_eq, interior_Icc,
      interior_closedBall _ (by norm_num)]
    ext x
    simp only [bRd, mem_sdiff, mem_prod, mem_Ioo,
      mem_Icc, mem_ball_zero_iff, mem_closedBall_zero_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hs, hn⟩, hnot⟩
      exact ⟨hs, lt_of_not_ge (fun h => hnot ⟨⟨hs.1.le, hs.2.le⟩, h⟩), hn⟩
    · rintro ⟨hs, hlo, hhi⟩
      exact ⟨⟨hs, hhi⟩, fun h => (not_lt_of_ge h.2) hlo⟩
  rw [aCJ, hdiff, closure_prod_eq,
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), abFk]
  rfl
noncomputable def rhU : frontier atW ≃ₜ
    frontier (aCJ bRd) :=
  Homeomorph.setCongr (congrArg frontier fxr.symm)
noncomputable def abFl {width : ℝ}
    (oT : 0 < width) (cQ : width ≤ (1 / 4 : ℝ)) :
    dJN rhU where
  width := width
  anr := oT
  dXv := cQ
  map := aK4
  afd := (iYc oT cQ).1
  injective := (iYc oT cQ).2.1
  inside := by
    rw [fxr]
    exact (iYc oT cQ).2.2.1
  proper := by
    rw [fxr]
    exact (iYc oT cQ).2.2.2.1
  arn := by
    intro x t ht hx
    rfl
  m3v := by
    exact (iYc oT cQ).2.2.2.2.1.preimage
      (Homeomorph.setCongr fxr).continuous
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (ℝ × ℝ)
local notation "W" => (ℝ × V2)
local notation "Q" => sphere (0 : V2) 1
def bVd : Set W := Icc (-1) 1 ×ˢ closedBall 0 1
def gXk : Set W :=
  Icc (-1) 1 ×ˢ ((norm : V2 → ℝ) ⁻¹' Icc 1 2)
private theorem abMH :
    closure (aoP \ bVd) = gXk := by
  have hclosed : IsClosed gXk :=
    isClosed_Icc.prod (isClosed_Icc.preimage continuous_norm)
  refine Subset.antisymm (closure_minimal ?_ hclosed) ?_
  · intro x hx
    refine ⟨hx.1.1, ?_, mem_closedBall_zero_iff.mp hx.1.2⟩
    by_contra hn
    exact hx.2 ⟨hx.1.1, mem_closedBall_zero_iff.mpr (lt_of_not_ge hn).le⟩
  · intro x hx
    by_cases hr : 1 < ‖x.2‖
    · exact subset_closure ⟨⟨hx.1, mem_closedBall_zero_iff.mpr hx.2.2⟩,
        fun hc => (not_lt_of_ge (mem_closedBall_zero_iff.mp hc.2)) hr⟩
    · have heq : ‖x.2‖ = 1 := le_antisymm (not_lt.mp hr) hx.2.1
      let f : ℝ → W := fun t => (x.1, t • x.2)
      have hf : Qg f := continuous_const.prodMk (continuous_id.smul continuous_const)
      have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖(f t).2‖ = t := by
        change ‖t • x.2‖ = t
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, heq, mul_one]
      have hmaps : MapsTo f (Ioc (1 : ℝ) 2) (aoP \ bVd) := by
        intro t ht
        have ht0 : 0 ≤ t := by linarith [ht.1]
        refine ⟨⟨hx.1, mem_closedBall_zero_iff.mpr ?_⟩, ?_⟩
        · rw [hnorm t ht0]
          exact ht.2
        · intro hc
          have h := mem_closedBall_zero_iff.mp hc.2
          rw [hnorm t ht0] at h
          exact (not_lt_of_ge h) ht.1
      have hbase : (1 : ℝ) ∈ closure (Ioc (1 : ℝ) 2) := by
        rw [closure_Ioc (by norm_num : (1 : ℝ) ≠ 2)]
        constructor <;> norm_num
      have hlim := hf.continuousWithinAt.mem_closure hbase hmaps
      simpa only [f, one_smul, Prod.mk.eta] using hlim
theorem rkg (A : W ≃ₜ W) (hAL : A '' aoP = aoP) :
    bwZ (A '' bVd) = A '' gXk := by
  have hdiff : A '' (aoP \ bVd) =
      aoP \ (A '' bVd) := by
    rw [image_sdiff A.injective, hAL]
  rw [bwZ, ← hdiff, ← A.image_closure, abMH]
theorem rkb
    (A : W ≃ₜ W) (hAL : A '' aoP = aoP)
    (hAf : EqOn A id (frontier aoP)) :
    ∃ rho : C(bwZ (A '' bVd), Q),
      (∀ y : bwZ (A '' bVd),
        (A.symm (y : W)).2 = ‖(A.symm (y : W)).2‖ • (rho y : V2)) ∧
      ∀ (s : ℝ), s = -1 ∨ s = 1 → ∀ (u : Q)
        (y : bwZ (A '' bVd)),
        (y : W) = (s, (3 / 2 : ℝ) • (u : V2)) → rho y = u := by
  let E0 := bwZ (A '' bVd)
  have hmem (y : E0) : A.symm (y : W) ∈ gXk := by
    have hy : (y : W) ∈ A '' gXk := rkg A hAL ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, A.symm_apply_apply]
    exact hx
  let free : C(E0, V2) :=
    ⟨fun y => (A.symm (y : W)).2,
      continuous_snd.comp (A.symm.continuous.comp continuous_subtype_val)⟩
  have hn (y : E0) : 0 < ‖free y‖ := lt_of_lt_of_le (by norm_num) (hmem y).2.1
  let rho : C(E0, Q) :=
    ⟨fun y => ⟨‖free y‖⁻¹ • free y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hn y),
        inv_mul_cancel₀ (hn y).ne'])⟩,
      ((free.continuous.norm.inv₀ (fun y => (hn y).ne')).smul free.continuous).subtype_mk _⟩
  refine ⟨rho, ?_, ?_⟩
  · intro y
    change free y = ‖free y‖ • (‖free y‖⁻¹ • free y)
    rw [smul_smul, mul_inv_cancel₀ (hn y).ne', one_smul]
  · intro s hs u y hy
    have hu : ‖(u : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hv : ‖(3 / 2 : ℝ) • (u : V2)‖ = (3 / 2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        hu, mul_one]
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by
      rcases hs with hs | hs <;> rw [hs] <;> norm_num
    have hpoint : (s, (3 / 2 : ℝ) • (u : V2)) ∈ frontier aoP := by
      refine ⟨subset_closure ⟨hsI, mem_closedBall_zero_iff.mpr (by rw [hv]; norm_num)⟩, ?_⟩
      intro hi
      rw [aoP, interior_prod_eq, interior_Icc] at hi
      rcases hs with hs | hs
      · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hi.1.1)
      · exact (lt_irrefl (1 : ℝ)) (hs ▸ hi.1.2)
    have hAi : A.symm (y : W) = (s, (3 / 2 : ℝ) • (u : V2)) := by
      apply A.injective
      rw [A.apply_symm_apply]
      exact hy.trans (hAf hpoint).symm
    have hfree : free y = (3 / 2 : ℝ) • (u : V2) := congrArg Prod.snd hAi
    apply Subtype.ext
    change ‖free y‖⁻¹ • free y = (u : V2)
    rw [hfree, hv, smul_smul, inv_mul_cancel₀ (by norm_num : (3 / 2 : ℝ) ≠ 0), one_smul]
theorem abMI
    (A : W ≃ₜ W) (hAL : A '' aoP = aoP)
    (hAf : EqOn A id (frontier aoP)) {B T : Set W}
    (hB : c8 W B (T ∪ aV2))
    (hBL : B ⊆ aoP) (hT : IsClosed T)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x)
    (hKB : A '' bVd ⊆ B) (hKT : Disjoint (A '' bVd) T) :
    aCJ B ⊆ bwZ (A '' bVd) ∧
      ∃ r : C(bwZ (A '' bVd), aCJ B),
        ∀ x : bwZ (A '' bVd),
          (x : W) ∈ aCJ B → (r x : W) = x := by
  obtain ⟨rho, _, jD⟩ := rkb A hAL hAf
  have hK : Qe (A '' bVd) :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : V2) 1)).image A.continuous
  exact abMJ hB hBL hT kS apy tau kB hfix
    hK hKB hKT rho (fun u y hy => jD (-1) (Or.inl rfl) u y hy)
end PoincareMT.aY.afP
end
section
open Set Metric
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ (afI κ)
local notation "V3" => (Fin 3 → ℝ)
theorem dJR.abOc
    (I : dJR κ)
    (h : Qa V V3) {b : ℝ} (hb : 1 < b)
    (hsource : ball (0 : ι → ℝ) b ×ˢ I.gXh ⊆ h.source) :
    ∃ e : Qa W V3,
      e.source ⊆ ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ ∧
      EqOn e (fun z : W => h (z.1, I.map z.2)) e.source ∧
      ∀ x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2,
        (x.1, QuotientAddGroup.mk x.2) ∈ e.source ∧
          e (x.1, QuotientAddGroup.mk x.2) = h x := by
  classical
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let : DiscreteTopology (afI κ) := inferInstance
  let π : V → W := fun x => (x.1, QuotientAddGroup.mk x.2)
  let U : Set V := ball (0 : ι → ℝ) b ×ˢ ball (0 : κ → ℝ) 3
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hinj : InjOn π U := by
    intro x hx y hy hxy
    apply Prod.ext
    · exact congrArg (fun z : W => z.1) hxy
    funext j
    have hq := congrFun (congrArg (aHc κ)
      (congrArg Prod.snd hxy)) j
    change ((x.2 j : ℝ) : AddCircle (4 * (128 : ℝ))) =
      ((y.2 j : ℝ) : Qf (4 * (128 : ℝ))) at hq
    have hxx : |x.2 j| < 3 := by
      simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm x.2 j).trans_lt (mem_ball_zero_iff.mp hx.2)
    have hyy : |y.2 j| < 3 := by
      simpa only [Real.norm_eq_abs] using
        (norm_le_pi_norm y.2 j).trans_lt (mem_ball_zero_iff.mp hy.2)
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (p := 4 * (128 : ℝ)) (a := -256) ?_ ?_).mp hq
    · exact ⟨by linarith [(abs_lt.mp hxx).1], by linarith [(abs_lt.mp hxx).2]⟩
    · exact ⟨by linarith [(abs_lt.mp hyy).1], by linarith [(abs_lt.mp hyy).2]⟩
  have hq : IsCoveringMap
      (QuotientAddGroup.mk : (κ → ℝ) →
        ((κ → ℝ) ⧸ (afI κ).toAddSubgroup)) :=
    ((afI κ).toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap
  have hπ : IsLocalHomeomorph π := hq.id_prod.isLocalHomeomorph
  let T : Qa V W :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict hinj.toPartialEquiv
      hπ.continuous.continuousOn
      (hπ.isOpenMap.comp hU.isOpenMap_subtype_val) hU
  have hUs : U ⊆ h.source := by
    intro x hx
    have hc := I.core x.2 (mem_ball_zero_iff.mp hx.2).le
    have hxK : x.2 ∈ I.gXh := by
      rw [← hc.2]
      exact I.image_subset ⟨QuotientAddGroup.mk x.2, hc.1, rfl⟩
    exact hsource ⟨hx.1, hxK⟩
  let e := T.symm.trans h
  have hpre (z : W) (hz : z ∈ e.source) :
      T.symm z ∈ U ∧ π (T.symm z) = z :=
    ⟨T.map_target hz.1, T.right_inv hz.1⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hy, heq⟩ := hpre z hz
    have hc := I.core (T.symm z).2 (mem_ball_zero_iff.mp hy.2).le
    rw [← heq]
    exact ⟨hy.1, hc.1⟩
  · intro z hz
    obtain ⟨hy, heq⟩ := hpre z hz
    have hc := I.core (T.symm z).2 (mem_ball_zero_iff.mp hy.2).le
    change h (T.symm z) = h (z.1, I.map z.2)
    apply congrArg h
    apply Prod.ext
    · exact congrArg (fun w : W => w.1) heq
    · have heq₂ : QuotientAddGroup.mk (T.symm z).2 = z.2 := congrArg Prod.snd heq
      rw [← heq₂, hc.2]
  · intro x hx
    have hxU : x ∈ U :=
      ⟨closedBall_subset_ball hb hx.1, closedBall_subset_ball (by norm_num) hx.2⟩
    have hTx : T.symm (π x) = x := T.left_inv hxU
    refine ⟨⟨T.map_source hxU, ?_⟩, ?_⟩
    · change T.symm (π x) ∈ h.source
      rw [hTx]
      exact hUs hxU
    · change h (T.symm (π x)) = h x
      rw [hTx]
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace Homeomorph
variable {E F : Type*}
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem f8.kn6
    {S : Set E} {D : Set F} {e : S ≃ₜ frontier D} (he : e.f8)
    (hD : Qe D) (brQ : Convex ℝ D) (a90 : (interior D).Nonempty)
    (cMd : Module.finrank ℝ F = 3) (hdim : Module.finrank ℝ E = 3)
    {C : Set E} (hC : Qe C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (hSC : S ⊆ interior C)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJC : J.space = C)
    (base : ∀ W : aIv E,
      W.bwY → W.cxf →
      (∀ c, W.aDx c = 0) → W.carrier ⊆ interior C →
      (∃ e : W.carrier ≃ₜ frontier (aqr 1), e.f8) →
      bY7 W.carrier C) :
    bY7 S C := by
  classical
  obtain ⟨K, hK, hKS, _, hpure, k9, _⟩ :=
    he.m6w hD brQ a90 cMd (0 : E →ᵃ[ℝ] ℝ)
  obtain ⟨L, hL⟩ := (K.asy hK).m6x (K := ℝ)
  let eK : K.space ≃ₜ frontier D := (Homeomorph.setCongr hKS).trans e
  have heK : eK.f8 :=
    (cD4 hKS K hK rfl).trans he
  have hKC : K.space ⊆ interior C := hKS.symm ▸ hSC
  have akj := K.abOQ hK
    hdim L.toAffineMap hL hpure k9 hD brQ a90 cMd eK heK
    hC hcv hne hKC J hJ hJC base
  exact hKS ▸ akj
end Homeomorph
end
section
open Set Topology
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} {ι : Type*} [Finite ι]
  {U : Set A.carrier}
theorem aaeW
    (hA : IsPreconnected (univ : Set A.carrier))
    (hU : IsOpen U) (hconnected : IsConnected U)
    (B : ι → ahm A)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall))
    (afW : frontier U = ⋃ i, frontier (B i).closedBall)
    (p : A.carrier) (hp : p ∈ U) (hpB : ∀ i, p ∉ (B i).closedBall) :
    (∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall) ∧
      U = (⋃ i, (B i).closedBall)ᶜ := by
  classical
  have hclosed (i) : IsClosed (B i).closedBall :=
    (bGR (B i) 1 (by norm_num)).isClosed
  have cLr (i) : Disjoint U (frontier (B i).closedBall) := by
    apply disjoint_left.mpr
    intro y hy hyf
    have auv : y ∈ frontier U := afW.symm ▸ mem_iUnion.mpr ⟨i, hyf⟩
    exact auv.2 (hU.interior_eq.symm ▸ hy)
  have hUB (i) : U ⊆ (B i).closedBallᶜ := by
    rcases f4M (hclosed i) hconnected.isPreconnected
        (cLr i) with hin | hout
    · exact (hpB i (interior_subset (hin hp))).elim
    · exact hout
  have mAw (i) : frontier (B i).closedBall ⊆ closure U := by
    intro y hy
    exact frontier_subset_closure (afW.symm ▸ mem_iUnion.mpr ⟨i, hy⟩)
  have mAx (i) : closure U ⊆ (interior (B i).closedBall)ᶜ :=
    closure_minimal (fun y hy h => hUB i hy (interior_subset h)) isOpen_interior.isClosed_compl
  have de3 (i) : IsPreconnected (B i).closedBallᶜ := by
    simpa only [iUnion_const] using (mAy hA
      (fun _ : Fin 1 => B i) (fun j k hjk => (hjk (Subsingleton.elim j k)).elim)
      p (fun _ => hpB i)).isPreconnected
  have hsep (i j : ι) (hij : i ≠ j) : Disjoint (B i).closedBall (B j).closedBall := by
    have aF5 (k l : ι)
        (hkl : Disjoint (frontier (B k).closedBall) (frontier (B l).closedBall))
        (hsub : (B k).closedBall ⊆ (B l).closedBall) : False := by
      obtain ⟨y, hy⟩ := (f4V (B k)).nonempty
      exact mAx l (mAw k hy)
        (iKv (hclosed k) hsub hkl
          ((hclosed k).frontier_subset hy))
    rcases qEZ (hclosed i) (hclosed j)
        (iKI (B i)).isPreconnected (de3 i)
        (f4V (B j)).isPreconnected (hdisjoint i j hij)
        p (hpB i) (hpB j) with h | h | h
    · exact h
    · exact (aF5 i j (hdisjoint i j hij) h).elim
    · exact (aF5 j i (hdisjoint i j hij).symm h).elim
  refine ⟨hsep, Subset.antisymm ?_ ?_⟩
  · intro y hy hunion
    obtain ⟨i, hi⟩ := mem_iUnion.mp hunion
    exact hUB i hy hi
  · have hc := mAy hA B hsep p hpB
    apply hc.isPreconnected.subset_of_closure_inter_subset hU
      ⟨p, by simpa only [mem_compl_iff, mem_iUnion, not_exists] using hpB, hp⟩
    rintro y ⟨a3k, aoF⟩
    by_contra hyU
    have auv : y ∈ frontier U := ⟨a3k, by simpa only [hU.interior_eq] using hyU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (afW ▸ auv)
    exact aoF (mem_iUnion.mpr ⟨i, (hclosed i).frontier_subset hi⟩)
theorem mAN
    (hA : IsPreconnected (univ : Set A.carrier))
    (hU : IsOpen U) (hconnected : IsConnected U)
    (B : ι → ahm A)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall))
    (afW : frontier U = ⋃ i, frontier (B i).closedBall) :
    (∃ i, closure U ⊆ (B i).closedBall) ∨
      ((∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall) ∧
        U = (⋃ i, (B i).closedBall)ᶜ) := by
  classical
  obtain ⟨p, hp⟩ := hconnected.nonempty
  by_cases lU : ∃ i, p ∈ (B i).closedBall
  · obtain ⟨i, hi⟩ := lU
    have hclosed : IsClosed (B i).closedBall :=
      (bGR (B i) 1 (by norm_num)).isClosed
    have kO : Disjoint U (frontier (B i).closedBall) := by
      apply disjoint_left.mpr
      intro y hy hyf
      have h := afW.symm ▸ mem_iUnion.mpr ⟨i, hyf⟩
      exact h.2 (hU.interior_eq.symm ▸ hy)
    rcases f4M hclosed hconnected.isPreconnected
        kO with hin | hout
    · exact Or.inl ⟨i, closure_minimal (hin.trans interior_subset) hclosed⟩
    · exact (hout hp hi).elim
  · exact Or.inr (aaeW hA hU hconnected B
      hdisjoint afW p hp (not_exists.mp lU))
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem z9l
    {A D : l5.{u}} {ι : Type*} [Finite ι]
    (B : ι → ahm A) (C : ι → ahm D)
    (E : ak4 A D (⋃ i, (B i).closedBall)ᶜ
      (⋃ i, (C i).closedBall)ᶜ)
    (hB : ∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall)
    (hC : ∀ i j, i ≠ j → Disjoint (C i).closedBall (C j).closedBall)
    (hmatch : ∀ i, ∃ r : ℝ, 0 < r ∧
      ∀ (z : aZ) (s : ℝ), 0 < s → s < r →
        E.map ((B i).map ((1 + s) • z.val)) = (C i).map ((1 + s) • z.val)) :
    ∃ d : Diffeomorph (𝓡 3) (𝓡 3) A.carrier D.carrier ∞,
      (∀ y ∈ (⋃ i, (B i).closedBall)ᶜ, d y = E.map y) ∧
      ∀ i (z : cZ), z ∈ Metric.closedBall 0 1 →
        d ((B i).map z) = (C i).map z := by
  classical
  obtain ⟨aB, haB, haB1, cQJ⟩ := qJO B hB
  obtain ⟨aC, haC, _, lgS⟩ := qJO C hC
  choose r hr hmatch using hmatch
  let a : ι → ℝ := fun i => min (aB i) (min (aC i) (r i))
  have ha (i) : 0 < a i := lt_min (haB i) (lt_min (haC i) (hr i))
  have mB1 (i) : a i ≤ aB i := min_le_left _ _
  have qJP (i) : a i ≤ aC i := (min_le_right _ _).trans (min_le_left _ _)
  have har (i) : a i ≤ r i := (min_le_right _ _).trans (min_le_right _ _)
  have ha1 (i) : a i < 1 := (mB1 i).trans_lt (haB1 i)
  let B' := fun i => coE (ha i) (ha1 i) (B i)
  let C' := fun i => coE (ha i) (ha1 i) (C i)
  have aUp : (⋃ i, (B' i).closedBall) = ⋃ i, (B i).closedBall :=
    iUnion_congr fun i => dW9 (ha i) (ha1 i) (B i)
  have aLJ : (⋃ i, (C' i).closedBall) = ⋃ i, (C i).closedBall :=
    iUnion_congr fun i => dW9 (ha i) (ha1 i) (C i)
  let E' : ak4 A D (⋃ i, (B' i).closedBall)ᶜ
      (⋃ i, (C' i).closedBall)ᶜ := {
    map := E.map
    inverse := E.inverse
    aoi := by simpa only [aUp, aLJ] using E.aoi
    axZ := by simpa only [aUp, aLJ] using E.axZ
    tA := by simpa only [aUp] using E.tA
    z7 := by simpa only [aLJ] using E.z7
    agA := by simpa only [aUp] using E.agA
    yF := by simpa only [aLJ] using E.yF }
  have hB' (i j : ι) (hij : i ≠ j) :
      Disjoint ((B' i).map '' Metric.ball 0 2) ((B' j).map '' Metric.ball 0 2) := by
    simp only [B', kba]
    exact (cQJ i j hij).mono
      (image_mono (Metric.ball_subset_ball (by linarith [mB1 i])))
      (image_mono (Metric.ball_subset_ball (by linarith [mB1 j])))
  have hC' (i j : ι) (hij : i ≠ j) :
      Disjoint ((C' i).map '' Metric.ball 0 2) ((C' j).map '' Metric.ball 0 2) := by
    simp only [C', kba]
    exact (lgS i j hij).mono
      (image_mono (Metric.ball_subset_ball (by linarith [qJP i])))
      (image_mono (Metric.ball_subset_ball (by linarith [qJP j])))
  have hmatch' (i : ι) (z : cZ) (hz : z ∈ Metric.ball 0 2)
      (hn : 1 < ‖z‖) : E'.map ((B' i).map z) = (C' i).map z := by
    have hn2 : ‖z‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hs : ‖z‖ - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have azW : z = (1 + (‖z‖ - 1)) • (aAq z).val :=
      (kah z).symm
    have fHX : (B' i).map z =
        (B i).map ((1 + a i * (‖z‖ - 1)) • (aAq z).val) :=
      (congrArg (B' i).map azW).trans
        (iKM (ha i) (ha1 i) (B i) _ hs)
    have aag5 : (C' i).map z =
        (C i).map ((1 + a i * (‖z‖ - 1)) • (aAq z).val) :=
      (congrArg (C' i).map azW).trans
        (iKM (ha i) (ha1 i) (C i) _ hs)
    change E.map ((B' i).map z) = (C' i).map z
    rw [fHX, aag5]
    exact hmatch i _ _ (mul_pos (ha i) hs.1)
      ((mul_lt_mul_of_pos_left hs.2 (ha i)).trans_le (by simpa using har i))
  let d := mB2 B' C' E' hB' hC' hmatch'
  refine ⟨d, ?_, ?_⟩
  · intro y hy
    exact aag6 B' C' E' hB' hC' hmatch'
      (by simpa only [aUp] using hy)
  · intro i z hz
    have bIw : z ∈ bni 1 (a i) (ha i) (ha1 i) ''
        Metric.closedBall 0 1 := by
      rw [kaW]
      exact hz
    obtain ⟨w, hw, rfl⟩ := bIw
    exact aag7 B' C' E' hB' hC' hmatch' i w
      (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hw)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
  [Nonempty (F.slice T).carrier] {P : ∀ i, auV F T hT i}
namespace dHt
variable (H : dHt F T hT P) (e : H.graph.edgeSet)
def mCk : Type u := (H.graph.deleteEdges {e.val}).ConnectedComponent
instance : Qb (H.mCk e) := ⊥
instance : DiscreteTopology (H.mCk e) := ⟨rfl⟩
noncomputable def f5t (v : dsJ F T hT) : H.mCk e :=
  (H.graph.deleteEdges {e.val}).connectedComponentMk v
theorem aai5 (f : H.graph.edgeSet) (hfe : f ≠ e) :
    H.f5t e (dfI F T hT P (H.coG f) false) =
      H.f5t e (dfI F T hT P (H.coG f) true) := by
  have hm : iLH F T hT P (H.coG f) ∈ (H.graph.deleteEdges {e.val}).edgeSet := by
    rw [H.kbm f, SimpleGraph.edgeSet_deleteEdges]
    exact ⟨f.property, fun h => hfe (Subtype.ext h)⟩
  exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    ((H.graph.deleteEdges {e.val}).mem_edgeSet.mp hm)
theorem aai6 :
    H.f5t e (dfI F T hT P (H.coG e) false) ≠
      H.f5t e (dfI F T hT P (H.coG e) true) := by
  have hb := SimpleGraph.isAcyclic_iff_forall_isBridge.mp H.acyclic e.property
  rw [← H.kbm e] at hb
  have hnr := SimpleGraph.isBridge_iff.mp hb
  change ¬ (H.graph.deleteEdges {iLH F T hT P (H.coG e)}).Reachable
    (dfI F T hT P (H.coG e) false)
    (dfI F T hT P (H.coG e) true) at hnr
  rw [H.kbm e] at hnr
  intro heq
  exact hnr (SimpleGraph.ConnectedComponent.exact heq)
theorem aai7 (S : Set (Fin (F.event T hT).w6))
    (he : H.coG e ∈ S) (hS : Sᶜ ⊆ H.fso)
    (i : Fin (F.event T hT).w6) (hi : i ∉ S) :
    H.f5t e (.inl (ConnectedComponents.mk (P i).cDI)) =
      H.f5t e (.inr (ConnectedComponents.mk (P i).bDM)) := by
  obtain ⟨f, hfi⟩ := hS hi
  have hfe : f ≠ e := by
    intro h
    subst f
    exact hi (hfi ▸ he)
  rw [← hfi]
  exact H.aai5 e f hfe
theorem aai8 (S : Set (Fin (F.event T hT).w6))
    (he : H.coG e ∈ S) (hS : Sᶜ ⊆ H.fso) :
    ConnectedComponents.mk
        ((bYv F T hT P S (⟨H.coG e, he⟩, false)).map 0) ≠
      ConnectedComponents.mk
        ((bYv F T hT P S (⟨H.coG e, he⟩, true)).map 0) :=
  z97 F T hT P S (H.f5t e)
    (H.aai7 e S he hS) _ _ (H.aai6 e)
end dHt
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem aafi
    {A Q : l5.{u}} (q : A.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    {I : Type*} [Finite I] (f : I → A.carrier → A.carrier)
    (hf : ∀ i, Qg (f i))
    (hfibers : ∀ x y, q x = q y → x = y ∨ ∃ i, y = f i x)
    (B : ahm A)
    (hdisjoint : ∀ i, Disjoint B.closedBall (f i '' B.closedBall)) :
    ∃ D : ahm Q,
      D.closedBall = q '' B.closedBall ∧
      frontier D.closedBall = q '' frontier B.closedBall := by
  obtain ⟨C, hCB, _, hsep⟩ :=
    aafj B f hf hdisjoint
  have hlocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞
      (q ∘ C.map) (Metric.ball 0 2) := by
    intro x
    exact (mBw A C x.property).comp (𝓡 3) Q.carrier
      (hq (C.map x.val))
  have hinj : InjOn (q ∘ C.map) (Metric.ball 0 2) := by
    intro x hx y hy hxy
    rcases hfibers (C.map x) (C.map y) hxy with heq | ⟨i, hi⟩
    · exact C.tA.injOn hx hy heq
    · exact (disjoint_left.mp (hsep i) (mem_image_of_mem C.map hy)
        ⟨C.map x, mem_image_of_mem C.map hx, hi.symm⟩).elim
  let D := qIZ (q ∘ C.map) hlocal hinj
  refine ⟨D, ?_, ?_⟩
  · change (q ∘ C.map) '' Metric.closedBall 0 1 = q '' B.closedBall
    rw [image_comp]
    exact congrArg (q '' ·) hCB
  · rw [eZA D, ← hCB, eZA C]
    change (q ∘ C.map) '' Metric.sphere 0 1 = q '' (C.map '' Metric.sphere 0 1)
    exact image_comp _ _ _
theorem aaaC
    {Q : l5.{u}}
    {G I : Type*} [Group G] [Finite G] [Finite I] [Nonempty I] [MulAction G I]
    (q : aqG.{u}.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (e : G → Diffeomorph (𝓡 3) (𝓡 3)
      aqG.{u}.carrier aqG.{u}.carrier ∞)
    (fg3 : ∀ x, e 1 x = x)
    (bdi : ∀ g, (e g).symm = e g⁻¹)
    (hfibers : ∀ x y, q x = q y → ∃ g : G, y = e g x)
    (hfree : ∀ (g : G) (i : I), g • i = i → g = 1)
    (B : I → ahm aqG.{u})
    (fq : ∀ (g : G) (i : I),
      frontier (B (g • i)).closedBall = e g '' frontier (B i).closedBall)
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint (frontier (B i).closedBall) (frontier (B j).closedBall))
    (p : aqG.{u}.carrier) (hp : ∀ i, p ∉ (B i).closedBall) :
    ∃ (i : I) (D : ahm Q),
      D.closedBall = q '' (B i).closedBall ∧
      frontier D.closedBall = q '' frontier (B i).closedBall := by
  obtain ⟨i, hi⟩ := aafk B hdisjoint p hp
  have kO (g : G) (hg : g ≠ 1) :
      Disjoint (B i).closedBall (e g '' frontier (B i).closedBall) := by
    rw [← fq]
    exact hi (g • i) (fun h => hg (hfree g i h))
  have hsep (g : G) (hg : g ≠ 1) :
      Disjoint (B i).closedBall (e g '' (B i).closedBall) := by
    apply z9a (B i) (e g) (kO g hg)
    rw [bdi]
    exact kO g⁻¹ (by simpa using hg)
  let f : {g : G // g ≠ 1} → aqG.{u}.carrier → aqG.{u}.carrier :=
    fun g => e g.val
  have aafl (x y) (hxy : q x = q y) : x = y ∨ ∃ g, y = f g x := by
    obtain ⟨g, hg⟩ := hfibers x y hxy
    by_cases hg1 : g = 1
    · left
      simpa only [hg1, fg3] using hg.symm
    · exact Or.inr ⟨⟨g, hg1⟩, hg⟩
  obtain ⟨D, hD, hDf⟩ := aafi q hq f
    (fun g => (e g.val).contMDiff.continuous) aafl (B i)
    (fun g => hsep g.val g.property)
  exact ⟨i, D, hD, hDf⟩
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
theorem qFY :
    bQD F T hT ≤ aEE F T hT P S :=
  (kar F T hT P).trans
    (iKO F T hT P S Set.univ (Set.subset_univ _))
theorem qFZ :
    azS F T hT ≤ aEE F T hT P S :=
  (kas F T hT P).trans
    (iKO F T hT P S Set.univ (Set.subset_univ _))
noncomputable def z9H :
    bQD F T hT → (aN5 F T hT P S).carrier :=
  aNk F T hT P S ∘ Set.inclusion (qFY F T hT P S)
noncomputable def z9I :
    azS F T hT → (aN5 F T hT P S).carrier :=
  aNk F T hT P S ∘ Set.inclusion (qFZ F T hT P S)
theorem z9J : Qg (z9H F T hT P S) :=
  (dHr F T hT P S).continuous.comp
    (continuous_inclusion (qFY F T hT P S))
theorem z9K : Qg (z9I F T hT P S) :=
  (dHr F T hT P S).continuous.comp
    (continuous_inclusion (qFZ F T hT P S))
noncomputable def dsL :
    dsJ F T hT → ConnectedComponents (aN5 F T hT P S).carrier :=
  Sum.elim (z9J F T hT P S).connectedComponentsMap
    (z9K F T hT P S).connectedComponentsMap
theorem z9L (i : Fin (F.event T hT).w6) (hi : i ∉ S)
    (x y : aEE F T hT P S)
    (hx : x.val ∈ (P i).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
    (hy : y.val ∈ (P i).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) :
    ConnectedComponents.mk (aNk F T hT P S x) =
      ConnectedComponents.mk (aNk F T hT P S y) := by
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  have hc : IsConnected (bQF F T hT P S i hi ''
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
    apply (isConnected_univ.prod (isConnected_Ioo (by norm_num))).image
    rw [← iKG F T hT P S i hi]
    exact (bQF F T hT P S i hi).toOpenPartialHomeomorph.continuousOn_toFun
  have hmem (z : aEE F T hT P S)
      (hz : z.val ∈ (P i).collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) :
      aNk F T hT P S z ∈ bQF F T hT P S i hi ''
        (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
    obtain ⟨w, hw, hwz⟩ := hz
    refine ⟨w, hw, ?_⟩
    rw [mz5]
    exact congrArg (aNk F T hT P S)
      (Subtype.ext ((iKF F T hT P S i hi w hw).trans hwz))
  exact ConnectedComponents.coe_eq_coe'.mpr (hc.subset_connectedComponent (hmem y hy) (hmem x hx))
theorem z9M (i : Fin (F.event T hT).w6) (hi : i ∉ S) :
    dsL F T hT P S (dfI F T hT P i false) =
      dsL F T hT P S (dfI F T hT P i true) := by
  apply z9L F T hT P S i hi
  · apply Set.image_mono _ (P i).qF0
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans zero_lt_one⟩
  · exact Set.image_mono coB (P i).qF1
theorem z9N (a : S × Bool) (x : auW)
    (hx : 1 < ‖x.val‖) :
    ConnectedComponents.mk
        (aNk F T hT P S (aL9 F T hT P S a x)) =
      dsL F T hT P S (dfI F T hT P a.1.val a.2) := by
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
        exact ⟨(z, -s), ⟨Set.mem_univ _, by linarith [hs.2.2], by linarith [hs.2.1]⟩, hmap⟩
      have hr : y.val ∈ bQD F T hT := (P i.val).eZE hneg
      exact congrArg (fun c => dsL F T hT P S (.inl c))
        ((P i.val).mzQ ⟨y.val, hr⟩ hneg)
  | true =>
      have hpos : y.val ∈ (P i.val).collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
        obtain ⟨z, hz, hmap⟩ := hy
        exact ⟨z, hz, hmap⟩
      have hd : y.val ∈ azS F T hT :=
        fun h => Set.disjoint_left.mp (P i.val).mAk hpos h
      exact congrArg (fun c => dsL F T hT P S (.inr c))
        ((P i.val).mzS ⟨y.val, hd⟩ hpos)
theorem qF2 (a : S × Bool) :
    ConnectedComponents.mk ((bYv F T hT P S a).map 0) =
      dsL F T hT P S (dfI F T hT P a.1.val a.2) := by
  let z := aAq 0
  have hz : ‖z.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  let x : auW := ⟨(3 / 2 : ℝ) • z.val, by
    change dist ((3 / 2 : ℝ) • z.val) 0 < 2
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hz]
    norm_num⟩
  have hx : 1 < ‖x.val‖ := by
    change 1 < ‖(3 / 2 : ℝ) • z.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hz]
    norm_num
  have hc : ConnectedComponents.mk ((bYv F T hT P S a).map x.val) =
      ConnectedComponents.mk ((bYv F T hT P S a).map 0) :=
    ConnectedComponents.coe_eq_coe'.mpr
      (iKB (bYv F T hT P S a)
        ⟨x.val, x.property, rfl⟩)
  rw [← hc, mAl F T hT P S a x hx]
  exact z9N F T hT P S a x hx
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
open Poincare.Topology
attribute [local instance] f5e iLm
variable (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
noncomputable def coz (p : e8) :
    aTR.{u}.carrier :=
  cDQ.cover (ciC R (aOF p))
theorem mBk (x y : vG) :
    cDQ.{u}.cover (ciC R x) =
        cDQ.cover (ciC R y) ↔
      x = y ∨ x = -y := by
  have hinj : Function.Injective (ciC R) :=
    (ciC R).injective
  rw [cDQ.fibers, ← qIG,
    hinj.eq_iff, hinj.eq_iff]
theorem qIH (x : vG) :
    cDQ.{u}.cover (ciC R x) =
        ciA R 0 ↔
      x = cKI 2 ∨ x = -cKI 2 := by
  change _ = cDQ.cover
    (ciC R (dfN 0)) ↔ _
  rw [qII, mBk]
theorem qIq (x y : e8) :
    coz.{u} R x = coz R y ↔
      x = y ∨ x = (-y.1, -y.2) := by
  have hinj : Function.Injective (aOF : e8 → vG) :=
    fun x y h => (jKM 2).toPartialEquiv.injOn
      (mem_univ x) (mem_univ y) h
  change cDQ.cover _ = cDQ.cover _ ↔ _
  rw [mBk, ← jRg, hinj.eq_iff, hinj.eq_iff]
theorem aaex (x : e8) :
    coz.{u} R x ≠ ciA R 0 := by
  intro h
  have hp := (qIH R (aOF x)).mp h
  have hn := gMY x
  change bUt (aOF x) ≠ 0 at hn
  exact hn ((mmr _).mpr hp)
theorem aadY : range (coz.{u} R) =
    {ciA R 0}ᶜ := by
  apply subset_antisymm
  · rintro _ ⟨x, rfl⟩
    exact aaex R x
  · intro y hy
    obtain ⟨a, ha⟩ := cDQ.surjective y
    let x := (ciC R).symm a
    have hx : x ∈ cg3 2 := by
      change bUt x ≠ 0
      intro ht
      have hp := (mmr x).mp ht
      have he := (qIH R x).mpr hp
      rw [show ciC R x = a from
        (ciC R).apply_symm_apply a, ha] at he
      exact hy he
    refine ⟨dV0 ⟨x, hx⟩, ?_⟩
    change cDQ.cover
      (ciC R (aOF (dV0 ⟨x, hx⟩))) = y
    rw [inA]
    exact ((congrArg cDQ.cover
      ((ciC R).apply_symm_apply a)).trans ha)
theorem iKq :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (coz.{u} R) := by
  intro x
  exact (((jKM 2).isLocalDiffeomorphAt
    ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (mem_univ x)).comp
      (𝓡 3) vG ((ciC R).isLocalDiffeomorph _)).comp
        (𝓡 3) aTR.carrier (cDQ.aHq _)
theorem aadZ (z : aZ) {t : ℝ} (ht : 0 < t) :
    coz.{u} R (z, t) = ciA R (t⁻¹ • z.val) := by
  have hv : coJ (t⁻¹ • z.val) = t⁻¹ • ciD (z, t) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 = t⁻¹ * t
      exact (inv_mul_cancel₀ ht.ne').symm
    · rfl
  have hn : ‖coJ (t⁻¹ • z.val)‖ = t⁻¹ * ‖ciD (z, t)‖ := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hs : dfN (t⁻¹ • z.val) = aOF (z, t) := by
    apply Subtype.ext
    change ‖coJ (t⁻¹ • z.val)‖⁻¹ •
      coJ (t⁻¹ • z.val) = _
    rw [hn, hv, mul_inv_rev, inv_inv, smul_smul, mul_assoc,
      mul_inv_cancel₀ ht.ne', mul_one]
    rfl
  exact congrArg (fun a => cDQ.cover (ciC R a)) hs.symm
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem aah1
    {X G : Type*} [Qb X] [T2Space X] [LocallyCompactSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X]
    {K : Set X} (hK : Qe K)
    (hdisjoint : ∀ g : G, g ≠ 1 → Disjoint K ((g • ·) '' K)) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      ∀ g : G, g ≠ 1 → Disjoint U ((g • ·) '' U) := by
  classical
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hK isOpen_univ (subset_univ K)
  let S : Set G := {g | g ≠ 1 ∧ ((g • ·) '' L ∩ L).Nonempty}
  have hS : S.Finite :=
    (finite_disjoint_inter_image (Γ := G) hL hL).subset (fun _ hg => hg.2)
  let := hS.fintype
  obtain ⟨V, hV, hKV, hsep⟩ := qJg hK
    (fun g : S => (g.val • ·)) (fun g => continuous_const_smul g.val)
    (fun g => hdisjoint g.val g.property.1)
  refine ⟨V ∩ interior L, hV.inter isOpen_interior, fun _ hx => ⟨hKV hx, hKL hx⟩,
    fun g hg => ?_⟩
  by_cases hs : g ∈ S
  · exact (hsep ⟨g, hs⟩).mono inter_subset_left (image_mono inter_subset_left)
  · apply disjoint_left.mpr
    rintro z hz ⟨x, hx, hzx⟩
    exact hs ⟨hg, z, ⟨x, interior_subset hx.2, hzx⟩, interior_subset hz.2⟩
theorem aah2
    {A : l5.{u}}
    {G : Type*} [Group G] [MulAction G A.carrier]
    [ContinuousConstSMul G A.carrier] [ProperlyDiscontinuousSMul G A.carrier]
    (B : ahm A)
    (hdisjoint : ∀ g : G, g ≠ 1 → Disjoint B.closedBall ((g • ·) '' B.closedBall)) :
    ∃ D : ahm A,
      D.closedBall = B.closedBall ∧ D.map 0 = B.map 0 ∧
        ∀ g : G, g ≠ 1 → Disjoint (D.map '' Metric.ball 0 2)
          ((g • ·) '' (D.map '' Metric.ball 0 2)) := by
  let : LocallyCompactSpace A.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) A.carrier
  obtain ⟨U, hU, hBU, hsep⟩ := aah1
    (bGR B 1 (by norm_num)) hdisjoint
  obtain ⟨D, hD, hcenter, hDU⟩ := kab B hU hBU
  exact ⟨D, hD, hcenter, fun g hg => (hsep g hg).mono hDU (image_mono hDU)⟩
theorem aah3
    {A Q : l5.{u}}
    {G : Type*} [Group G] [MulAction G A.carrier]
    [ContinuousConstSMul G A.carrier] [ProperlyDiscontinuousSMul G A.carrier]
    (q : A.carrier → Q.carrier)
    (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hfibers : ∀ x y, q x = q y → ∃ g : G, y = g • x)
    (B : ahm A)
    (hdisjoint : ∀ g : G, g ≠ 1 → Disjoint B.closedBall ((g • ·) '' B.closedBall)) :
    ∃ D : ahm Q,
      D.closedBall = q '' B.closedBall ∧ D.map 0 = q (B.map 0) ∧
        frontier D.closedBall = q '' frontier B.closedBall := by
  obtain ⟨C, hCB, hcenter, hsep⟩ :=
    aah2 B hdisjoint
  have hlocal : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞
      (q ∘ C.map) (Metric.ball 0 2) := by
    intro x
    exact (mBw A C x.property).comp (𝓡 3) Q.carrier
      (hq (C.map x.val))
  have hinj : Set.InjOn (q ∘ C.map) (Metric.ball 0 2) := by
    intro x hx y hy hxy
    obtain ⟨g, hg⟩ := hfibers (C.map x) (C.map y) hxy
    by_cases hunit : g = 1
    · subst g
      exact C.tA.injOn hx hy (by simpa only [one_smul] using hg.symm)
    · exact (disjoint_left.mp (hsep g hunit) (mem_image_of_mem C.map hy)
        ⟨C.map x, mem_image_of_mem C.map hx, hg.symm⟩).elim
  let D := qIZ (q ∘ C.map) hlocal hinj
  refine ⟨D, ?_, ?_, ?_⟩
  · change (q ∘ C.map) '' Metric.closedBall 0 1 = q '' B.closedBall
    rw [image_comp]
    exact congrArg (fun S => q '' S) hCB
  · change q (C.map 0) = q (B.map 0)
    rw [hcenter]
  · rw [eZA D, ← hCB, eZA C]
    exact image_comp q C.map (Metric.sphere 0 1)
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
  (i : Fin (F.event T hT).w6)
noncomputable def aMa (positive : Bool) :
    ahm (aN5 F T hT P (insert i S)) :=
  bYv F T hT P (insert i S) (⟨i, Set.mem_insert i S⟩, positive)
variable (hi : i ∉ S)
include hi in
theorem aajY :
    qJi F T hT P S (insert i S) =
      (aMa F T hT P S i false).closedBall ∪
        (aMa F T hT P S i true).closedBall := by
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
    have hai : a.val.1.val = i := (Set.mem_insert_iff.mp a.val.1.property).resolve_right a.property
    have heq : a.val = (⟨i, Set.mem_insert i S⟩, a.val.2) :=
      Prod.ext (Subtype.ext hai) rfl
    rw [heq] at ha
    cases hs : a.val.2
    · simp only [hs] at ha
      exact Or.inl ha
    · simp only [hs] at ha
      exact Or.inr ha
  · intro q hq
    rcases hq with hq | hq
    · exact Set.mem_iUnion.mpr ⟨⟨(⟨i, Set.mem_insert i S⟩, false), hi⟩, hq⟩
    · exact Set.mem_iUnion.mpr ⟨⟨(⟨i, Set.mem_insert i S⟩, true), hi⟩, hq⟩
include hi in
theorem aajZ :
    cUM F T hT P (insert i S \ S) =
      (P i).collar '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
    have hji : j.val = i := (Set.mem_insert_iff.mp j.property.1).resolve_right j.property.2
    change q ∈ (P j.val).collar '' (Set.univ ×ˢ ({0} : Set ℝ)) at hj
    rw [hji] at hj
    exact hj
  · intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨i, Set.mem_insert i S, hi⟩, hq⟩
theorem aaj0 :
    fsm F T hT P S (insert i S) =
      bQF F T hT P S i hi '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
  rw [z8Z]
  unfold fsm
  rw [aajZ F T hT P S i hi]
include hi in
theorem eZZ :
    (bM9 F T hT P S (insert i S) (Set.subset_insert i S) :
      Set (aN5 F T hT P (insert i S)).carrier) =
        ((aMa F T hT P S i false).closedBall ∪
          (aMa F T hT P S i true).closedBall)ᶜ := by
  rw [aafO, aajY F T hT P S i hi]
theorem gQu :
    (dfQ F T hT P S (insert i S) (Set.subset_insert i S) :
      Set (aN5 F T hT P S).carrier) =
        (bQF F T hT P S i hi '' (Set.univ ×ˢ ({0} : Set ℝ)))ᶜ := by
  change (fsm F T hT P S (insert i S))ᶜ = _
  rw [aaj0 F T hT P S i hi]
noncomputable def qKU :
    bM9 F T hT P S (insert i S) (Set.subset_insert i S) := by
  let y : aEE F T hT P (insert i S) :=
    ⟨(P i).collar (bpn false (aAq 0, 1 / 2)),
      mAi F T hT P (insert i S) i false
        ⟨(aAq 0, 1 / 2), ⟨Set.mem_univ _, by norm_num⟩, rfl⟩⟩
  exact ⟨aNk F T hT P (insert i S) y,
    fsl F T hT P S (insert i S) (Set.subset_insert i S) y⟩
noncomputable def cDS :
    ak4 (aN5 F T hT P (insert i S))
      (aN5 F T hT P S)
      (bM9 F T hT P S (insert i S) (Set.subset_insert i S))
      (dfQ F T hT P S (insert i S) (Set.subset_insert i S)) :=
  kay _ _
    (kbc F T hT P S (insert i S) (Set.subset_insert i S))
    (qKU F T hT P S i)
theorem aaj1 (positive : Bool) (x : auW)
    (hx : 1 < ‖x.val‖) :
    (cDS F T hT P S i).map
      ((aMa F T hT P S i positive).map x.val) =
        aNk F T hT P S (dfJ F T hT P S
          (insert i S) (Set.subset_insert i S)
          (aL9 F T hT P (insert i S) (⟨i, Set.mem_insert i S⟩, positive) x)) := by
  have hmem : (aMa F T hT P S i positive).map x.val ∈
      bM9 F T hT P S (insert i S) (Set.subset_insert i S) :=
    iLx F T hT P S (insert i S) (Set.subset_insert i S)
      (⟨i, Set.mem_insert i S⟩, positive) x hx
  have heq := aahR
    (A := aN5 F T hT P (insert i S)) (B := aN5 F T hT P S)
    (bM9 F T hT P S (insert i S) (Set.subset_insert i S))
    (dfQ F T hT P S (insert i S) (Set.subset_insert i S))
    (kbc F T hT P S (insert i S) (Set.subset_insert i S))
    (qKU F T hT P S i) ((aMa F T hT P S i positive).map x.val) hmem
  exact heq.trans (aafY F T hT P S (insert i S) (Set.subset_insert i S)
    (⟨i, Set.mem_insert i S⟩, positive) x hx)
end PoincareMT.M38
end
