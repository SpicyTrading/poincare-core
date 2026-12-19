/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import PoincareCore.Part101
import PoincareCore.Part100
import PoincareCore.Part084
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => SimplyConnectedSpace
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => DecidableEq
local notation:max "Qi" => Continuous
local notation:max "Qj" => ChartedSpace
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => DifferentiableAt
local notation:max "Qm" => IsCompact
local notation:max "Qn" => AffineIndependent
local notation:max "Qo" => IsManifold
local notation:max "Qp" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set ContinuousLinearMap
namespace ContinuousLinearMap
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
def acXT (J : F →L[ℝ] E) (S : Set E) :
    {Q : J.gcH // InjOn Q.val S} ≃ₜ cjp J S where
  toFun Q := ⟨Q.val.val, Q.val.property, Q.property⟩
  invFun Q := ⟨⟨Q.val, Q.property.1⟩, Q.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun _ => _)
  continuous_invFun := continuous_subtype_val.subtype_mk (fun _ => _) |>.subtype_mk (fun _ => _)
end ContinuousLinearMap
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qb F] [Qe ℝ F]
  [FiniteDimensional ℝ F]
noncomputable def acXU (K : SimplicialComplex ℝ E)
    (hv : Qn ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E))
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ))
    (hJ : Function.Injective J) :
    ((affineSpan ℝ (s : Set E)).direction.cWO J).range.ktY
        (K.ags s).space ≃ₜ
      cjp ((affineSpan ℝ (s : Set E)).direction.cWO J)
        (K.ags s).space := by
  let L := (affineSpan ℝ (s : Set E)).direction
  let J' := L.cWO J
  have hJ' : Function.Injective J' := L.rLW hJ
  refine ((J'.geU hJ').subtype ?_).trans
    (acXT J' (K.ags s).space)
  intro P
  rw [← K.acXV hv hs hp J
    ((J'.geU hJ') P).val
      ((J'.geU hJ') P).property,
    J'.niy hJ']
theorem acXW (K : SimplicialComplex ℝ E)
    (hv : Qn ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E))
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ))
    (hJ : Function.Injective J)
    [ContractibleSpace (cjp J
      ((affineSpan ℝ (s : Set E)).direction.cWN p ''
        (K.ags s).space))] :
    ContractibleSpace (Submodule.ktY
      ((affineSpan ℝ (s : Set E)).direction.cWO J).range
      (K.ags s).space) := by
  let := K.acXX hs p J
  exact (K.acXU hv hs hp J hJ).contractibleSpace
theorem m7s (K : SimplicialComplex ℝ E)
    (hv : Qn ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E))
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ))
    (hJ : Function.Injective J)
    {t : Finset E} (ht : t ∈ (K.ags s).faces)
    (hframe : ((affineSpan ℝ (s : Set E)).direction.cWO J).range ≤
      (affineSpan ℝ (t : Set E)).direction)
    [ContractibleSpace (cjp J
      ((affineSpan ℝ (s : Set E)).direction.cWN p ''
        (K.ags s).space))] :
    ContractibleSpace (c5T
      (Module.finrank ℝ F + Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction)
      (K.ags s).space) := by
  let L := (affineSpan ℝ (s : Set E)).direction
  let J' := L.cWO J
  have hdim : Module.finrank ℝ J'.range = Module.finrank ℝ F + Module.finrank ℝ L := by
    rw [LinearMap.finrank_range_of_inj (L.rLW hJ), Module.finrank_prod]
  let := K.acXW hv hs hp J hJ
  exact (rFm _ (K.ags s).space J'.range hdim
    (fun _ hP => ((K.ags s).nix ht hP).mono_left
      hframe)).contractibleSpace
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
omit [Qh E] in
theorem m3T
    (K : SimplicialComplex ℝ E) {s t u w : Finset E}
    (hscard : s.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces) (hw : w ∈ K.faces)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (dgL : w.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (hsw : s ⊆ w) (htu : t ≠ u)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    w = t ∨ w = u := by
  have aga := K.iN1
    hscard ht hu htcard hucard hst hsu htu hxs
  obtain ⟨y, hyw, aB5⟩ :=
    (convex_convexHull ℝ (w : Set E)).cwx
      isOpen_interior ⟨x, convexHull_mono hsw (intrinsicInterior_subset hxs), aga⟩
  rcases interior_subset aB5 with hyt | hyu
  · exact Or.inl (Finset.eq_of_subset_of_card_le
      (K.aIr hw ht hyw hyt) (by omega))
  · exact Or.inr (Finset.eq_of_subset_of_card_le
      (K.aIr hw hu hyw hyu) (by omega))
theorem coY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ E)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    (K.aaQ s).vertices.ncard = 2 := by
  classical
  obtain ⟨x, hxs, aga⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      isOpen_interior nZ
  obtain ⟨t, ht, u, hu, hst, hsu, htcard, hucard, htu⟩ :=
    K.iYy hK hs hscard hxs aga
  obtain ⟨p, hps, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hst (show s.card + 1 = t.card by omega))
  obtain ⟨q, hqs, hqu⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hsu (show s.card + 1 = u.card by omega))
  have hpq : p ≠ q := by
    intro he
    apply htu
    rw [← hpt, ← hqu, he]
  have hpoint {v : E} (hvs : v ∉ s) (n8 : insert v s ∈ K.faces) :
      v ∈ (K.aaQ s).vertices := by
    refine ⟨K.down_closed n8 (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self v s)) (Finset.singleton_nonempty v), ?_, ?_⟩
    · simpa using hvs
    · simpa only [Finset.union_singleton] using n8
  have hp : p ∈ (K.aaQ s).vertices := hpoint hps (hpt.symm ▸ ht)
  have hq : q ∈ (K.aaQ s).vertices := hpoint hqs (hqu.symm ▸ hu)
  have hset : (K.aaQ s).vertices = {p, q} := by
    ext v
    constructor
    · intro hv
      have hvs : v ∉ s := (K.cwm s hv).2
      have hw : insert v s ∈ K.faces := by
        simpa only [Finset.union_singleton] using hv.2.2
      have dgL : (insert v s).card = Module.finrank ℝ E + 1 := by
        rw [Finset.card_insert_of_notMem hvs, hscard]
      rcases K.m3T hscard ht hu hw htcard hucard dgL
        hst hsu (Finset.subset_insert v s) htu hxs with he | he
      · have hvp : v ∈ insert p s := (he.trans hpt.symm) ▸ Finset.mem_insert_self v s
        exact Or.inl ((Finset.mem_insert.mp hvp).resolve_right hvs)
      · have hvq : v ∈ insert q s := (he.trans hqu.symm) ▸ Finset.mem_insert_self v s
        exact Or.inr ((Finset.mem_insert.mp hvq).resolve_right hvs)
    · rintro (rfl | rfl)
      · exact hp
      · exact hq
  exact ncard_eq_two.mpr ⟨p, q, hpq, hset⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
private theorem rLR
    (K : SimplicialComplex ℝ E) {s t u : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ E)
    (htc : t.card = Module.finrank ℝ E + 1)
    (huc : u.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hzero : ∀ x ∈ s, A x = 0) :
    0 < A (t.centroid ℝ id) ∨ 0 < A (u.centroid ℝ id) := by
  classical
  have kH {v : Finset E} (hsv : s ⊆ v) (hvc : v.card = Module.finrank ℝ E + 1) :
      (∀ x ∈ v, A x ≤ 0) ∨ (∀ x ∈ v, 0 ≤ A x) := by
    obtain ⟨p, _, he⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hsv, by omega⟩
    by_cases hp : A p ≤ 0
    · left
      intro x hx
      rw [← he] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · exact (hzero x hx).le
    · right
      intro x hx
      rw [← he] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (lt_of_not_ge hp).le
      · exact (hzero x hx).symm.le
  by_contra hnone
  have aBR : A (t.centroid ℝ id) ≤ 0 :=
    le_of_not_gt (fun h => hnone (Or.inl h))
  have iog : A (u.centroid ℝ id) ≤ 0 :=
    le_of_not_gt (fun h => hnone (Or.inr h))
  have aOw := t.fs8 (K.nonempty_of_mem_faces ht)
    A (kH hst htc) aBR
  have frS := u.fs8 (K.nonempty_of_mem_faces hu)
    A (kH hsu huc) iog
  obtain ⟨x, hxs⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  have amE : A x = 0 := convexHull_min hzero
    ((convex_singleton (0 : ℝ)).affine_preimage A) (intrinsicInterior_subset hxs)
  have aga := K.iN1 hsc ht hu htc huc hst hsu htu hxs
  have hsub : convexHull ℝ (t : Set E) ∪ convexHull ℝ (u : Set E) ⊆ {y | A y ≤ 0} :=
    fun y hy => hy.elim (aOw y) (frS y)
  have hlt := interior_mono hsub aga
  rw [A.gTm hA] at hlt
  exact (ne_of_lt hlt) amE
theorem m1U
    (K : SimplicialComplex ℝ E) {s t u : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = Module.finrank ℝ E)
    (htc : t.card = Module.finrank ℝ E + 1)
    (huc : u.card = Module.finrank ℝ E + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) (hzero : ∀ x ∈ s, A x = 0) :
    (A (t.centroid ℝ id) < 0 ∧ 0 < A (u.centroid ℝ id)) ∨
      (0 < A (t.centroid ℝ id) ∧ A (u.centroid ℝ id) < 0) := by
  have hpos := rLR K hs ht hu hsc htc huc hst hsu htu A hA hzero
  have iCC : (-A).linear ≠ 0 := by simpa using hA
  have hneg := rLR K hs ht hu hsc htc huc hst hsu htu (-A)
    iCC (by intro x hx; simp only [AffineMap.coe_neg, Pi.neg_apply, hzero x hx, neg_zero])
  simp only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] at hneg
  rcases hpos with htpos | hupos <;> rcases hneg with aOw | frS
  · exact (not_lt_of_ge aOw.le htpos).elim
  · exact Or.inr ⟨htpos, frS⟩
  · exact Or.inl ⟨aOw, hupos⟩
  · exact (not_lt_of_ge frS.le hupos).elim
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E F X : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
  [Qb X] [Qe ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.blH {s b : Set X}
    (hs : c8 E s b) (a : E ≃L[ℝ] F) : c8 F s b := by
  obtain ⟨hb, C, hC, hcv, hne, G, hG, hGb⟩ := hs
  obtain ⟨_, ⟨J, hJ, hJC, _⟩, _⟩ := hG.symm
  have a3w : fF a C :=
    ⟨J, hJ, hJC, J.wY a.toContinuousAffineEquiv.toContinuousAffineMap⟩
  obtain ⟨A, hA, a53⟩ := a3w.akI a.injective.injOn
  have hane : (interior (a '' C)).Nonempty := by
    change (interior (a.toHomeomorph '' C)).Nonempty
    rw [← a.toHomeomorph.image_interior C]
    exact hne.image a
  refine ⟨hb, a '' C, hC.image a.continuous, hcv.linear_image a.toLinearMap,
    hane, G.trans A, hG.trans hA, ?_⟩
  intro x
  rw [hGb]
  change (G x : E) ∈ frontier C ↔ (A (G x) : F) ∈ frontier (a '' C)
  rw [a53]
  change (G x : E) ∈ frontier C ↔ a.toHomeomorph (G x) ∈ frontier (a.toHomeomorph '' C)
  rw [← a.toHomeomorph.image_frontier C]
  constructor
  · exact fun hx => ⟨G x, hx, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact a.injective he ▸ hz
end Set
end
section
open Set
namespace Geometry
variable {E F X ι : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
  [FiniteDimensional ℝ F] [Qd X]
theorem f6s
    (e : ι → Qa X F) (B : Qa X F)
    (hcover : ∀ y ∈ B.source, ∃ i, y ∈ (e i).source)
    (hB : ∀ i, (e i).symm.trans B ∈ jz F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : fF f K.space)
    (himage : MapsTo f K.space B.target) :
    e5 e (B.symm ∘ f) K.space := by
  have hc : ContinuousOn (B.symm ∘ f) K.space :=
    B.symm.continuousOn.comp hf.continuousOn himage
  refine ⟨hc, ?_⟩
  intro x
  obtain ⟨i, hxi⟩ := hcover (B.symm (f x)) (B.map_target (himage x.property))
  let O : Set K.space := (fun y => B.symm (f y)) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hc.domRestrict
  obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJO⟩ :=
    K.a7f hK x hO hxi
  have hJi : MapsTo (B.symm ∘ f) J.space (e i).source := by
    intro y hy
    exact hJO (show (⟨y, hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
  have apo : k7 (B.symm.trans (e i))
      (B.symm.trans (e i)).source := by
    have hrev := (jz F).symm (hB i)
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using
      ((aTW F _).mp hrev).1
  have aae := apo.afH (hf.restrict J hJ hJK)
    (fun y hy => ⟨himage (hJK hy), hJi hy⟩)
  exact ⟨i, J, V, hJ, hJK, hV, hxV, hVJ, hJi, aae⟩
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
theorem j3.f6L
    {e : ι → Qa X V3} {R : Set X}
    (he : j3 e R) (x : R) :
    ∃ B : Qa X V3,
      (x : X) ∈ B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ell (B x) = 0 ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  by_cases hxf : (x : X) ∈ frontier R
  · obtain ⟨ell, v, B, hv, hxB, hzero, lV, kF⟩ := he.halfspace x hxf
    exact ⟨B, hxB, lV, Or.inr ⟨ell, v, hv, hzero, kF⟩⟩
  · have hxi : (x : X) ∈ interior R := by
      by_contra hnot
      exact hxf (he.closed.frontier_eq.symm.subset ⟨x.property, hnot⟩)
    obtain ⟨i, hi⟩ := he.cover x
    let B := (e i).restrOpen (interior R) isOpen_interior
    refine ⟨B, ⟨hi, hxi⟩, ?_, Or.inl (fun _ hy => interior_subset hy.2)⟩
    intro j
    apply (amL _).mpr
    exact ((amL _).mp (he.compatible j i)).mono
      ((e j).symm.trans B).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qb E] [Qe ℝ E]
  [Qh E] [Qd X]
theorem kdA
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (B : Qa X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    InjOn (fun z => B (g z)) (K.jZ p).space ∧
      ∃ V : Set V3, IsOpen V ∧ B (g p) ∈ V ∧
        (V ⊆ (fun z => B (g z)) '' (K.jZ p).space ∨
          ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
            V ∩ {z | 0 ≤ ell z} ⊆ (fun z => B (g z)) '' (K.jZ p).space ∧
            (fun z => B (g z)) '' (K.jZ p).space ⊆ {z | 0 ≤ ell z} ∧
            ∀ z ∈ (K.jZ p).space,
              (g z : X) ∈ frontier R ↔ ell (B (g z)) = 0) := by
  obtain ⟨hinj, O, hO, hpO, hOB, hOR⟩ :=
    K.gRz hK H g hg hp B hsource
  refine ⟨hinj, B '' O, B.isOpen_image_of_subset_source hO hOB,
    mem_image_of_mem B hpO, ?_⟩
  rcases wD with hinterior | ⟨ell, v, hv, kF⟩
  · left
    rintro z ⟨x, xQ, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hOR ⟨xQ, hinterior (hOB xQ)⟩
    exact ⟨y, hy, congrArg B hyx⟩
  · right
    refine ⟨ell, v, hv, ?_, ?_, ?_⟩
    · rintro z ⟨⟨x, xQ, rfl⟩, e0g⟩
      obtain ⟨y, hy, hyx⟩ := hOR ⟨xQ, (kF x (hOB xQ)).mpr e0g⟩
      exact ⟨y, hy, congrArg B hyx⟩
    · rintro z ⟨x, hx, rfl⟩
      exact (kF (g x) (hsource hx)).mp (g x).property
    · have hlin : ell.toAffineMap.linear ≠ 0 := by
        intro h
        have hval : ell.toAffineMap.linear v = 1 := hv
        rw [h] at hval
        exact zero_ne_one hval
      intro z hz
      exact ((B.aN7 ell hlin kF).apply_mem_iff
        (hsource hz)).symm
end PoincareMT.aY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
open scoped Topology
universe u
namespace PoincareMT.aY.bUN
variable {S : Type u} [Qd S] (τ : S ≃ₜ S)
  (hτ : Function.Involutive τ)
def f6R (x : S) : Set (Model τ hτ) :=
  projection τ hτ '' (connectedComponent x ×ˢ (univ : Set unitInterval))
theorem kd3 [LocallyConnectedSpace S] (x : S) :
    f6R τ hτ x = connectedComponent (aCm τ hτ x) := by
  have hpre : projection τ hτ ⁻¹' f6R τ hτ x =
      (connectedComponent x ×ˢ (univ : Set unitInterval)) ∪
        (a0O τ) ⁻¹' (connectedComponent x ×ˢ (univ : Set unitInterval)) := by
    ext z
    constructor
    · rintro ⟨w,hw,he⟩
      rcases (clW τ hτ w z).mp he with rfl | he
      · exact Or.inl hw
      · exact Or.inr (by
          change a0O τ z ∈ connectedComponent x ×ˢ (univ : Set unitInterval)
          rw [← he]
          exact hw)
    · rintro (hz | hz)
      · exact ⟨z,hz,rfl⟩
      · exact ⟨a0O τ z,hz,aaAH τ hτ z⟩
  have hopen : IsOpen (f6R τ hτ x) := by
    apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
    change IsOpen (projection τ hτ ⁻¹' f6R τ hτ x)
    rw [hpre]
    exact ((isOpen_connectedComponent : IsOpen (connectedComponent x)).prod isOpen_univ).union
      (((isOpen_connectedComponent : IsOpen (connectedComponent x)).prod isOpen_univ).preimage
        (a0O τ).continuous)
  have hclosed : IsClosed (f6R τ hτ x) :=
    bGY.qQN _ _ _
      (isClosed_connectedComponent.prod isClosed_univ)
  have hconn : IsConnected (f6R τ hτ x) :=
    (isConnected_connectedComponent.prod isConnected_univ).image _
      (continuous_projection τ hτ).continuousOn
  have hx : aCm τ hτ x ∈ f6R τ hτ x :=
    ⟨(x,0),⟨mem_connectedComponent,mem_univ _⟩,rfl⟩
  exact (hconn.subset_connectedComponent hx).antisymm
    (isPreconnected_connectedComponent.subset_isClopen ⟨hclosed,hopen⟩
      ⟨_,mem_connectedComponent,hx⟩)
include hτ in
theorem aaAI {x : S} (hx : τ x ∈ connectedComponent x) :
    ∀ y, y ∈ connectedComponent x ↔ τ y ∈ connectedComponent x := by
  have hmap : MapsTo τ (connectedComponent x) (connectedComponent x) := by
    intro y hy
    have h := τ.continuous.image_connectedComponent_subset x ⟨y,hy,rfl⟩
    rwa [← connectedComponent_eq hx] at h
  intro y
  exact ⟨fun hy => hmap hy,fun hy => hτ y ▸ hmap hy⟩
def kd2 {x : S} (hx : τ x ∈ connectedComponent x) :
    connectedComponent x ≃ₜ connectedComponent x :=
  τ.subtype (aaAI τ hτ hx)
theorem mIg {x : S} (hx : τ x ∈ connectedComponent x) :
    Function.Involutive (kd2 τ hτ hx) := by
  intro y
  exact Subtype.ext (hτ y)
theorem aaAD [CompactSpace S] [T2Space S]
    [LocallyConnectedSpace S] (x : S) (hx : τ x ∈ connectedComponent x) :
    ∃ W : Model (kd2 τ hτ hx) (mIg τ hτ hx) ≃ₜ
        connectedComponent (aCm τ hτ x),
      ∀ z, (W (projection _ _ z) : Model τ hτ) = projection τ hτ (z.1.val,z.2) := by
  let C := connectedComponent x
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let θ := kd2 τ hτ hx
  let hθ := mIg τ hτ hx
  let f : C × unitInterval → connectedComponent (aCm τ hτ x) := fun z =>
    ⟨projection τ hτ (z.1.val,z.2),(kd3 τ hτ x).le
      ⟨(z.1.val,z.2),⟨z.1.property,mem_univ _⟩,rfl⟩⟩
  have hf : Qi f := ((continuous_projection τ hτ).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have qQ6 : ∀ a b, (bGY.eB1 (a0O θ)
      (eai θ hθ)).r a b → f a = f b := by
    intro a b hab
    apply Subtype.ext
    apply (clW τ hτ _ _).mpr
    rcases hab with rfl | hab
    · exact Or.inl rfl
    · exact Or.inr (congrArg (fun z : C × unitInterval => (z.1.val,z.2)) hab)
  let φ : Model θ hθ → connectedComponent (aCm τ hτ x) := _root_.Quotient.lift f qQ6
  have hc : Qi φ := hf.quotient_lift qQ6
  have hi : Function.Injective φ := by
    intro z w
    induction z using Quotient.inductionOn with | _ a =>
      induction w using Quotient.inductionOn with | _ b =>
        intro hab
        apply (clW θ hθ a b).mpr
        have he := (clW τ hτ _ _).mp (congrArg Subtype.val hab)
        rcases he with he | he
        · apply Or.inl
          apply Prod.ext
          · exact Subtype.ext (congrArg Prod.fst he)
          · exact congrArg (fun z : S × unitInterval => z.2) he
        · apply Or.inr
          apply Prod.ext
          · exact Subtype.ext (congrArg Prod.fst he)
          · exact congrArg (fun z : S × unitInterval => z.2) he
  have hs : Function.Surjective φ := by
    rintro ⟨y,hy⟩
    obtain ⟨z,hz,rfl⟩ := (kd3 τ hτ x).ge hy
    exact ⟨projection θ hθ (⟨z.1,hz.1⟩,z.2),rfl⟩
  exact ⟨(Equiv.ofBijective φ ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap,
    fun _ => rfl⟩
theorem aaAF [CompactSpace S] [T2Space S]
    [LocallyConnectedSpace S] (x : S) (hx : τ x ∉ connectedComponent x) :
    ∃ W : (connectedComponent x × unitInterval) ≃ₜ
        connectedComponent (aCm τ hτ x),
      ∀ z, (W z : Model τ hτ) = projection τ hτ (z.1.val,z.2) := by
  let C := connectedComponent x
  let : CompactSpace C := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  let f : C × unitInterval → connectedComponent (aCm τ hτ x) := fun z =>
    ⟨projection τ hτ (z.1.val,z.2),(kd3 τ hτ x).le
      ⟨(z.1.val,z.2),⟨z.1.property,mem_univ _⟩,rfl⟩⟩
  have hf : Qi f := ((continuous_projection τ hτ).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have hi : Function.Injective f := by
    intro a b hab
    rcases (clW τ hτ _ _).mp (congrArg Subtype.val hab) with he | he
    · apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst he)
      · exact congrArg (fun z : S × unitInterval => z.2) he
    · have ha : τ b.1.val ∈ connectedComponent x := by
        have he1 : a.1.val = τ b.1.val := congrArg Prod.fst he
        rw [← he1]
        exact a.1.property
      have hb : τ b.1.val ∈ connectedComponent (τ x) :=
        τ.continuous.image_connectedComponent_subset x ⟨b.1.val,b.1.property,rfl⟩
      have hh := (connectedComponent_eq ha).trans (connectedComponent_eq hb).symm
      exact (hx (hh ▸ (mem_connectedComponent : τ x ∈ connectedComponent (τ x)))).elim
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨z,hz,rfl⟩ := (kd3 τ hτ x).ge hy
    exact ⟨(⟨z.1,hz.1⟩,z.2),rfl⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap,
    fun _ => rfl⟩
end PoincareMT.aY.bUN
end
end
section
open Set
namespace PoincareMT.aY
theorem f5B
    {X κ : Type*} [Qd X] [Finite κ]
    {A : κ → Type*} [∀ i, Qd (A i)]
    (R Q : Set X) (O S : κ → Set X)
    (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i, O i) (hcQ : IsClosed Q)
    (hCR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hS : ∀ i z, (W i z : X) ∈ S i ↔ (z.2 : ℝ) = 1 / 2)
    (hSC : ∀ i, S i ⊆ closure (O i)) :
    ∃ r : X → X,
      ContinuousOn r (R \ ⋃ i, S i) ∧
      MapsTo r (R \ ⋃ i, S i) Q ∧ EqOn r id Q ∧
      (∀ x ∈ R \ ⋃ i, S i, r x ∈ connectedComponentIn (R \ ⋃ i, S i) x) ∧
      (∀ x ∈ Q, connectedComponentIn Q x = connectedComponentIn (R \ ⋃ i, S i) x ∩ Q) ∧
      ∀ x ∈ R \ ⋃ i, S i,
        connectedComponentIn Q (r x) = connectedComponentIn (R \ ⋃ i, S i) x ∩ Q := by
  classical
  let U := R \ ⋃ i, S i
  have hQU : Q ⊆ U := by
    intro x hx
    have hx' := hQ.subset hx
    refine ⟨hx'.1,?_⟩
    intro hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    let z := (W i).symm ⟨x,hSC i hi⟩
    have hWz : (W i z : X) = x := congrArg Subtype.val ((W i).apply_symm_apply _)
    have ht : (z.2 : ℝ) = 1 / 2 := (hS i z).mp (hWz.symm ▸ hi)
    have xQ : x ∈ O i := hWz ▸ (hO i z).mpr (by rw [ht]; norm_num)
    exact hx'.2 (mem_iUnion.mpr ⟨i,xQ⟩)
  obtain ⟨F,hF0,hF1,arE⟩ :=
    qLv R Q O S W hQ hcQ hCR hdis hO hS hSC
  let r : X → X := fun x => if hx : x ∈ U then (F (1,⟨x,hx⟩) : X) else x
  have hr (x : U) : r x = (F (1,x) : X) := by
    simp only [r,dif_pos x.property]
    rfl
  have hrc : ContinuousOn r U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : U.domRestrict r = fun x : U => (F (1,x) : X) := funext hr
    rw [heq]
    exact continuous_subtype_val.comp (F.continuous.comp (continuous_const.prodMk continuous_id))
  have hrQ : MapsTo r U Q := by
    intro x hx
    rw [hr ⟨x,hx⟩]
    exact hF1 ⟨x,hx⟩
  have a2N : EqOn r id Q := by
    intro x hx
    rw [hr ⟨x,hQU hx⟩,arE 1 _ hx]
    rfl
  have cQy (x : X) (hx : x ∈ U) : r x ∈ connectedComponentIn U x := by
    let p : unitInterval → X := fun t => (F (t,⟨x,hx⟩) : X)
    have hp : Qi p := continuous_subtype_val.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const))
    have hp0 : p 0 = x := congrArg Subtype.val (hF0 ⟨x,hx⟩)
    have hp1 : p 1 = r x := (hr ⟨x,hx⟩).symm
    have hpU : range p ⊆ U := by
      rintro _ ⟨t,rfl⟩
      exact (F (t,⟨x,hx⟩)).property
    have hsub := (isConnected_range hp).isPreconnected.subset_connectedComponentIn
      (show x ∈ range p from ⟨0,hp0⟩) hpU
    exact hsub ⟨1,hp1⟩
  have xO (x : X) (hx : x ∈ Q) :
      connectedComponentIn Q x = connectedComponentIn U x ∩ Q := by
    apply Subset.antisymm
    · exact subset_inter (connectedComponentIn_mono x hQU) (connectedComponentIn_subset _ _)
    · rintro y ⟨hy,hyQ⟩
      have him := hrc.mapsTo_connectedComponentIn (hQU hx) hy
      have hsubset : r '' U ⊆ Q := mapsTo_iff_image_subset.mp hrQ
      have hh := connectedComponentIn_mono (r x) hsubset him
      rwa [a2N hx,a2N hyQ] at hh
  refine ⟨r,hrc,hrQ,a2N,cQy,xO,?_⟩
  intro x hx
  rw [xO _ (hrQ hx),connectedComponentIn_eq (cQy x hx)]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {X ι : Type*} [Qd X]
  {e : ι → Qa X (Fin 3 → ℝ)}
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
private theorem mDY {R B Z : Set X}
    (bLL : closure (interior B) = B) (hBR : B ⊆ R) (hZ : IsClosed Z)
    (cW : frontier B ⊆ frontier R ∪ Z)
    {x : X} (hxB : x ∈ B) (hxZ : x ∉ Z)
    (H : Qa X V3) (hxH : x ∈ H.source)
    (ell : V3 →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (kF : ∀ y ∈ H.source, y ∈ R ↔ 0 ≤ ell (H y)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ∩ R ⊆ B \ Z := by
  let V := H.target ∩ H.symm ⁻¹' Zᶜ
  have hV : IsOpen V := H.isOpen_inter_preimage_symm hZ.isOpen_compl
  have hxV : H x ∈ V := ⟨H.map_source hxH, by
    change H.symm (H x) ∉ Z
    rwa [H.left_inv hxH]⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV (H x) hxV
  let U := H.source ∩ H ⁻¹' ball (H x) r
  have hU : IsOpen U := H.isOpen_inter_preimage isOpen_ball
  have hxU : x ∈ U := ⟨hxH, mem_ball_self hr⟩
  have hUZ (y : X) (hy : y ∈ U) : y ∉ Z := by
    have h := (hrV hy.2).2
    change H.symm (H y) ∉ Z at h
    rwa [H.left_inv hy.1] at h
  have bex := H.aN7 ell hell kF
  let P := ball (H x) r ∩ {z | 0 < ell z}
  have iMv : Convex ℝ P := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).affine_preimage ell.toAffineMap)
  have bFN : P ⊆ H.target := fun _ hz => (hrV hz.1).1
  have hpre : IsPreconnected (H.symm '' P) := iMv.isPreconnected.image H.symm
    (H.continuousOn_invFun.mono bFN)
  have kO : Disjoint (frontier (interior B)) (H.symm '' P) := by
    apply disjoint_left.mpr
    rintro y hy ⟨z, hz, rfl⟩
    have hzT := bFN hz
    have hzU : H.symm z ∈ U := ⟨H.map_target hzT, by
      change H (H.symm z) ∈ ball (H x) r
      rw [H.right_inv hzT]
      exact hz.1⟩
    have hyR : H.symm z ∈ frontier R := by
      rcases cW (frontier_interior_subset hy) with h | h
      · exact h
      · exact False.elim (hUZ _ hzU h)
    have hzero := (bex.apply_mem_iff (H.map_target hzT)).mpr hyR
    rw [H.right_inv hzT] at hzero
    exact (ne_of_gt hz.2) hzero
  have an3 : x ∈ closure (interior B) := bLL.symm.subset hxB
  obtain ⟨z, hzU, hzB⟩ := mem_closure_iff.mp an3 U hU hxU
  have hzR : z ∈ interior R := interior_mono hBR hzB
  have hzpos : 0 < ell (H z) := by
    have hle := (kF z hzU.1).mp (interior_subset hzR)
    have hne : ell (H z) ≠ 0 := fun h =>
      ((bex.apply_mem_iff hzU.1).mp h).2 hzR
    exact lt_of_le_of_ne hle (Ne.symm hne)
  have nZ : ((H.symm '' P) ∩ interior B).Nonempty :=
    ⟨z, ⟨H z, ⟨hzU.2, hzpos⟩, H.left_inv hzU.1⟩, hzB⟩
  have hsub := hpre.aTT isOpen_interior kO nZ
  have mDZ : IsOpenMap (ell : V3 → ℝ) :=
    ell.toAffineMap.isOpenMap ell.continuous
      (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have mD0 : closure {z : V3 | 0 < ell z} = {z : V3 | 0 ≤ ell z} := by
    change closure ((ell : V3 → ℝ) ⁻¹' Ioi 0) = (ell : V3 → ℝ) ⁻¹' Ici 0
    rw [← mDZ.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  refine ⟨U, hU, hxU, ?_⟩
  rintro y ⟨hyU, hyR⟩
  have cl5 : H y ∈ closure P := isOpen_ball.inter_closure
    ⟨hyU.2, mD0.symm.subset ((kF y hyU.1).mp hyR)⟩
  have caD : H.symm (H y) ∈ closure (H.symm '' P) :=
    mem_closure_image
      (H.continuousOn_invFun.continuousAt (H.open_target.mem_nhds (H.map_source hyU.1)))
      cl5
  rw [H.left_inv hyU.1] at caD
  exact ⟨bLL.subset (closure_mono hsub caD), hUZ y hyU⟩
theorem j3.gQI {R B Z : Set X}
    (hR : j3 e R)
    (bLL : closure (interior B) = B) (hBR : B ⊆ R) (hZ : IsClosed Z)
    (cW : frontier B ⊆ frontier R ∪ Z) :
    IsOpen ((Subtype.val : R → X) ⁻¹' (B \ Z)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change (x : X) ∈ B \ Z at hx
  by_cases hxf : (x : X) ∈ frontier R
  · obtain ⟨ell, v, H, hv, hxH, _, _, kF⟩ := hR.halfspace x hxf
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro he
      have hv' : ell.toAffineMap.linear v = 1 := hv
      rw [he] at hv'
      norm_num at hv'
    obtain ⟨U, hU, hxU, hUR⟩ :=
      mDY bLL hBR hZ cW hx.1 hx.2 H hxH ell hell kF
    apply Filter.mem_of_superset ((hU.preimage continuous_subtype_val).mem_nhds hxU)
    intro y hy
    exact hUR ⟨hy, y.property⟩
  · have aga : (x : X) ∈ interior B := by
      by_contra hn
      rcases cW ⟨subset_closure hx.1, hn⟩ with h | h
      · exact hxf h
      · exact hx.2 h
    have hU : IsOpen (interior B \ Z) := isOpen_interior.sdiff hZ
    apply Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds ⟨aga, hx.2⟩)
    intro y hy
    exact ⟨interior_subset hy.1, hy.2⟩
end PoincareMT.aY
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
theorem aaMe
    {E : Type*} [Qb E] [Qe ℝ E] [Qh E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) {u : E} (hu : u ≠ 0)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ↔ x ∈ segment ℝ 0 u) :
    (K.lJ.pZ.neighborSet ⟨0, hzero⟩).ncard = 1 := by
  have bbJ : ∀ᶠ x in 𝓝 (0 : E),
      x ∈ K.space ∩ {y | (0 : E →ₗ[ℝ] ℝ) y = 0} ↔
        x ∈ segment ℝ 0 u ∪ segment ℝ 0 u := by
    simpa using hlocal
  have hnorm : NormedSpace.normalize '' (K.link 0).space = {NormedSpace.normalize u} := by
    simpa using K.iPp hK hzero
      (0 : E →ₗ[ℝ] ℝ) hu hu bbJ
  have hcard : (K.link 0).space.ncard = 1 := by
    rw [← K.ciF.ncard_image, hnorm, ncard_singleton]
  obtain ⟨v, hv⟩ := ncard_eq_one.mp hcard
  have aeu : (K.link 0).vertices = {v} := by
    apply Subset.antisymm
    · exact (K.link 0).vertices_subset_space.trans hv.subset
    · have f7r : v ∈ (K.link 0).space := hv.symm ▸ mem_singleton v
      obtain ⟨a, ha, _⟩ := mem_space_iff.mp f7r
      obtain ⟨w, hw⟩ := (K.link 0).nonempty_of_mem_faces ha
      have hwv : w = v := hv.subset ((K.link 0).subset_space ha hw)
      exact singleton_subset_iff.mpr (hwv ▸ (K.link 0).ala ha hw)
  rw [K.cpl, K.aYo, aeu,
    ncard_singleton]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
private theorem aaXm
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite) {a b : V}
    (hab : a.1 < b.1) (hup : ∀ x ∈ K.space, 0 ≤ x.2)
    (hzero : ∀ x ∈ K.space, x.2 = 0 → x = a ∨ x = b) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K.space,
      a.1 - x.1 ≤ C * x.2 ∧ x.1 - b.1 ≤ C * x.2 := by
  classical
  have hv : K.vertices.Finite := hK.preimage Finset.singleton_injective.injOn
  let r : V → ℝ := fun x => (|a.1 - x.1| + |x.1 - b.1|) / x.2
  obtain ⟨R, hR⟩ := (hv.image r).bddAbove
  let C := max R 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right R 0]
  have am4 (x : V) (hx : x ∈ K.vertices) :
      a.1 - x.1 ≤ C * x.2 ∧ x.1 - b.1 ≤ C * x.2 := by
    have hxK := K.vertices_subset_space hx
    by_cases hx0 : x.2 = 0
    · rcases hzero x hxK hx0 with rfl | rfl <;> simp only [hx0, mul_zero] <;>
        constructor <;> linarith
    · have hxpos : 0 < x.2 := lt_of_le_of_ne (hup x hxK) (Ne.symm hx0)
      have hr : r x ≤ R := hR (mem_image_of_mem r hx)
      have hbound : |a.1 - x.1| + |x.1 - b.1| < C * x.2 := by
        apply (div_lt_iff₀ hxpos).mp
        exact hr.trans_lt (by dsimp [C]; linarith [le_max_left R 0])
      constructor <;> linarith [le_abs_self (a.1 - x.1),
        le_abs_self (x.1 - b.1), abs_nonneg (a.1 - x.1), abs_nonneg (x.1 - b.1)]
  let l : V →ᵃ[ℝ] ℝ := AffineMap.const ℝ V a.1 -
    (LinearMap.fst ℝ ℝ ℝ).toAffineMap - C • (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let r' : V →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
    AffineMap.const ℝ V b.1 - C • (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have hcv : Convex ℝ {x : V | l x ≤ 0 ∧ r' x ≤ 0} :=
    ((convex_Iic (0 : ℝ)).affine_preimage l).inter
      ((convex_Iic (0 : ℝ)).affine_preimage r')
  refine ⟨C, hC, ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hh : l x ≤ 0 ∧ r' x ≤ 0 := convexHull_min (fun y hy => by
    have h := am4 y (K.ala hs hy)
    change a.1 - y.1 - C * y.2 ≤ 0 ∧ y.1 - b.1 - C * y.2 ≤ 0
    constructor <;> linarith) hcv hxs
  change a.1 - x.1 - C * x.2 ≤ 0 ∧ x.1 - b.1 - C * x.2 ≤ 0 at hh
  constructor <;> linarith
theorem qZp {W : Set V} {a b : V}
    (hW : c8 ℝ W {a, b}) (hab : a.1 < b.1)
    (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ x ∈ W, 0 ≤ x.2)
    (hzero : W ∩ {x : V | x.2 = 0} = {a, b}) :
    ∃ D : Set V, Qm D ∧ Convex ℝ D ∧
      c8 V D (frontier D) ∧
      a ∈ frontier D ∧ b ∈ frontier D ∧
      W ⊆ D ∧ segment ℝ a b ⊆ D ∧
      W \ {a, b} ⊆ interior D ∧ segment ℝ a b \ {a, b} ⊆ interior D ∧
      D ∩ {x : V | x.2 = 0} = segment ℝ a b := by
  classical
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨c, hc, hbound⟩ := aaXm K hK hab
    (fun x hx => hup x (hKs ▸ hx))
    (fun x hx hx0 => hzero.subset ⟨hKs ▸ hx, hx0⟩)
  have aq1 (x : V) (hx : x ∈ W) :
      a.1 - x.1 ≤ c * x.2 ∧ x.1 - b.1 ≤ c * x.2 := hbound x (hKs.symm ▸ hx)
  obtain ⟨r, hr⟩ := (hW.isCompact.image continuous_snd).bddAbove
  let R := max r 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right r 0]
  have htop (x : V) (hx : x ∈ W) : x.2 < R :=
    (hr (mem_image_of_mem Prod.snd hx)).trans_lt
      (by dsimp [R]; linarith [le_max_left r 0])
  let C := c + 1
  have hC : 0 < C := by dsimp [C]; linarith
  let A : Fin 3 → V →ᵃ[ℝ] ℝ := ![
    AffineMap.const ℝ V a.1 - (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
      C • (LinearMap.snd ℝ ℝ ℝ).toAffineMap,
    (LinearMap.fst ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ V b.1 -
      C • (LinearMap.snd ℝ ℝ ℝ).toAffineMap,
    (LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ V R]
  have hA0 (x : V) : A 0 x = a.1 - x.1 - C * x.2 := rfl
  have hA1 (x : V) : A 1 x = x.1 - b.1 - C * x.2 := rfl
  have hA2 (x : V) : A 2 x = x.2 - R := rfl
  have hA (i : Fin 3) : (A i).linear ≠ 0 := by
    intro hz
    fin_cases i
    · have hh := congrArg (fun f : V →ₗ[ℝ] ℝ => f (1, 0)) hz
      norm_num [A] at hh
    · have hh := congrArg (fun f : V →ₗ[ℝ] ℝ => f (1, 0)) hz
      norm_num [A] at hh
    · have hh := congrArg (fun f : V →ₗ[ℝ] ℝ => f (0, 1)) hz
      norm_num [A] at hh
  let D := {x : V | ∀ i, A i x ≤ 0}
  have hmem (x : V) : x ∈ D ↔
      a.1 - x.1 ≤ C * x.2 ∧ x.1 - b.1 ≤ C * x.2 ∧ x.2 ≤ R := by
    constructor
    · intro hx
      have h0 := hx 0
      have h1 := hx 1
      have h2 := hx 2
      rw [hA0] at h0
      rw [hA1] at h1
      rw [hA2] at h2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · change a.1 - x.1 - C * x.2 ≤ 0; linarith
      · change x.1 - b.1 - C * x.2 ≤ 0; linarith
      · change x.2 - R ≤ 0; linarith
  have hint : interior D = {x : V | ∀ i, A i x < 0} :=
    eCy A hA
  have hstrict (x : V) (hl : a.1 - x.1 < C * x.2)
      (hr' : x.1 - b.1 < C * x.2) (ht : x.2 < R) : x ∈ interior D := by
    rw [hint]
    intro i
    fin_cases i
    · change a.1 - x.1 - C * x.2 < 0; linarith
    · change x.1 - b.1 - C * x.2 < 0; linarith
    · change x.2 - R < 0; linarith
  have hclosed : IsClosed D := by
    simp only [D, ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (A i).continuous_of_finiteDimensional continuous_const
  have hcompact : Qm D := by
    apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed
      (s := Icc (a.1 - C * R) (b.1 + C * R) ×ˢ Icc ((a.1 - b.1) / (2 * C)) R)
    intro x hx
    obtain ⟨hl, hr', ht⟩ := (hmem x).mp hx
    have hy : C * x.2 ≤ C * R := mul_le_mul_of_nonneg_left ht hC.le
    refine ⟨⟨by linarith, by linarith⟩, ?_, ht⟩
    apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
    nlinarith
  have hconvex : Convex ℝ D := by
    change Convex ℝ {x : V | ∀ i, A i x ≤ 0}
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic (0 : ℝ)).affine_preimage (A i)
  have agG : ((a.1 + b.1) / 2, 0) ∈ interior D := by
    apply hstrict <;> dsimp <;> linarith
  have hball : c8 V D (frontier D) := by
    apply e11 hcompact (Finset.univ.image A)
      _ ⟨_, agG⟩
    ext x
    simp only [D, mem_ofPred_eq, Finset.forall_mem_image, Finset.mem_univ, true_implies]
  have haD : a ∈ D := by
    rw [hmem, ha, mul_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hbD : b ∈ D := by
    rw [hmem, hb, mul_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  have haF : a ∈ frontier D := by
    rw [frontier, hclosed.closure_eq]
    refine ⟨haD, ?_⟩
    intro hi
    have hh := (hint.subset hi) 0
    rw [hA0, ha] at hh
    simp at hh
  have hbF : b ∈ frontier D := by
    rw [frontier, hclosed.closure_eq]
    refine ⟨hbD, ?_⟩
    intro hi
    have hh := (hint.subset hi) 1
    rw [hA1, hb] at hh
    simp at hh
  have gTl : W \ {a, b} ⊆ interior D := by
    rintro x ⟨hx, hn⟩
    have hxpos : 0 < x.2 := lt_of_le_of_ne (hup x hx) (by
      intro hh
      exact hn (hzero.subset ⟨hx, hh.symm⟩))
    have hh := aq1 x hx
    apply hstrict x _ _ (htop x hx) <;> dsimp [C] <;> nlinarith
  have hWD : W ⊆ D := by
    intro x hx
    by_cases he : x ∈ ({a, b} : Set V)
    · rcases he with rfl | rfl
      · exact haD
      · exact hbD
    · exact interior_subset (gTl ⟨hx, he⟩)
  have acW : segment ℝ a b ⊆ D := hconvex.segment_subset haD hbD
  have kgG (x : V) (hx : x ∈ segment ℝ a b) : x.2 = 0 := by
    rw [((bbn.ccR hab.ne).mp hx).2]
    simp [bbn.height, ha, hb]
  refine ⟨D, hcompact, hconvex, hball, haF, hbF, hWD, acW, gTl, ?_, ?_⟩
  · rintro x ⟨hx, hn⟩
    have beQ := (bbn.ccR hab.ne).mp hx
    have hx0 := kgG x hx
    rw [uIcc_of_le hab.le] at beQ
    have hxa : a.1 < x.1 := lt_of_le_of_ne beQ.1.1 (by
      intro hh
      exact hn (Or.inl (Prod.ext hh.symm (hx0.trans ha.symm))))
    have hxb : x.1 < b.1 := lt_of_le_of_ne beQ.1.2 (by
      intro hh
      exact hn (Or.inr (Prod.ext hh (hx0.trans hb.symm))))
    apply hstrict <;> simp only [hx0, mul_zero] <;> linarith
  · ext x
    constructor
    · rintro ⟨hx, hx0⟩
      change x.2 = 0 at hx0
      have hh := (hmem x).mp hx
      apply (bbn.ccR hab.ne).mpr
      rw [uIcc_of_le hab.le]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa only [hx0, mul_zero, sub_nonpos] using hh.1
      · simpa only [hx0, mul_zero, sub_nonpos] using hh.2.1
      · simp [bbn.height, ha, hb, hx0]
    · intro hx
      exact ⟨acW hx, kgG x hx⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem qPW
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    {p n : Set E} (hp : IsClosed p) (hn : IsClosed n)
    (hu : p ∪ n = K.space) (hi : p ∩ n = L.space) :
    ∃ P : SimplicialComplex ℝ E, P ≤ K ∧ L ≤ P ∧
      P.faces.Finite ∧ P.space = p := by
  let P : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ p}
      indep := fun hs => K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hPK : P ≤ K := fun _ hs => hs.1
  have hLp : L.space ⊆ p := hi.symm.subset.trans inter_subset_left
  have hLP : L ≤ P := fun _ hs => ⟨hLK hs, (L.convexHull_subset_space hs).trans hLp⟩
  have hPp : P.space ⊆ p := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  refine ⟨P, hPK, hLP, hK.subset hPK, hPp.antisymm ?_⟩
  intro x hx
  by_cases hxL : x ∈ L.space
  · exact zV hLP hxL
  have hxK : x ∈ K.space := hu.subset (Or.inl hx)
  obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
  have f6C : ∀ y ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)), y ∉ L.space := by
    intro y hy hyL
    have hsL := K.bNj L hLK hs hy hyL
    exact hxL (L.convexHull_subset_space hsL (intrinsicInterior_subset hxs))
  have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ p := by
    intro y hy
    by_contra hyp
    have hyn : y ∈ n := (hu.symm.subset
      (K.convexHull_subset_space hs (intrinsicInterior_subset hy))).resolve_left hyp
    obtain ⟨z, hz, hzp, hzn⟩ := isPreconnected_closed_iff.mp
      (convex_convexHull ℝ (s : Set E)).intrinsicInterior.isPreconnected p n hp hn
      (fun z hz => hu.symm.subset (K.convexHull_subset_space hs (intrinsicInterior_subset hz)))
      ⟨x, hxs, hx⟩ ⟨y, hy, hyn⟩
    exact f6C z hz (hi.subset ⟨hzp, hzn⟩)
  have n8 : convexHull ℝ (s : Set E) ⊆ p :=
    (convex_convexHull ℝ (s : Set E)).e0X.trans
      (closure_minimal hrel hp)
  exact P.convexHull_subset_space ⟨hs, n8⟩ (intrinsicInterior_subset hxs)
theorem aar1
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    {p n : Set E} (hp : IsClosed p) (hn : IsClosed n)
    (hu : p ∪ n = K.space) (hi : p ∩ n = L.space) :
    ∃ P M : SimplicialComplex ℝ E,
      P ≤ K ∧ M ≤ K ∧ L ≤ P ∧ L ≤ M ∧ P.faces.Finite ∧ M.faces.Finite ∧
      P.space = p ∧ M.space = n ∧
      (∀ s ∈ K.faces, s ∈ P.faces ∨ s ∈ M.faces) ∧
      P.faces ∩ M.faces = L.faces := by
  obtain ⟨P, hPK, hLP, hP, hPs⟩ := K.qPW L hK hLK hp hn hu hi
  obtain ⟨M, hMK, hLM, hM, hMs⟩ := K.qPW L hK hLK hn hp
    ((union_comm n p).trans hu) ((inter_comm n p).trans hi)
  refine ⟨P, M, hPK, hMK, hLP, hLM, hP, hM, hPs, hMs, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
      (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
    rcases hu.symm.subset (K.convexHull_subset_space hs (intrinsicInterior_subset hx)) with hp | hn
    · exact Or.inl (K.bNj P hPK hs hx (hPs.symm.subset hp))
    · exact Or.inr (K.bNj M hMK hs hx (hMs.symm.subset hn))
  · ext s
    constructor
    · rintro ⟨hsP, hsM⟩
      obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
        (Finset.coe_nonempty.mpr (P.nonempty_of_mem_faces hsP)).convexHull
      exact K.bNj L hLK (hPK hsP) hx
        (hi.subset ⟨hPs.subset (P.convexHull_subset_space hsP (intrinsicInterior_subset hx)),
          hMs.subset (M.convexHull_subset_space hsM (intrinsicInterior_subset hx))⟩)
    · exact fun hs => ⟨hLP hs, hLM hs⟩
omit [FiniteDimensional ℝ E] in
theorem qOj
    (K L P M : SimplicialComplex ℝ E) (hLP : L ≤ P)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces)
    (hcover : ∀ s ∈ K.faces, s ∈ P.faces ∨ s ∈ M.faces)
    (hinter : P.faces ∩ M.faces = L.faces) :
    ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ P.vertices) → s ∈ P.faces := by
  intro s hs hvP
  rcases hcover s hs with hsP | hsM
  · exact hsP
  · apply hLP (kL s hs ?_)
    intro v hv
    have hvM : v ∈ M.vertices :=
      M.down_closed hsM (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    exact hinter.subset ⟨hvP v hv, hvM⟩
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem mGY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} {B : Set E} (hB : IsConnected B)
    (egr : B ⊆ (K.ags {p}).space \ {p})
    (iJ : insert p B ∈ 𝓝[K.space] p) : IsConnected (K.link p).space := by
  obtain ⟨R, bFH, czZ, fs9⟩ := K.kdw hK {p}
  have qPV : B ⊆ (K.ags {p}).space \
      (affineSpan ℝ (({p} : Finset E) : Set E) : Set E) := by
    simpa using egr
  obtain ⟨U, hU, hpU, hUB⟩ := mem_nhdsWithin.mp iJ
  have himage : R '' B = (K.aaQ {p}).space := by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact czZ (qPV hx)
    · intro y hy
      have hlocal : ∀ᶠ r : ℝ in 𝓝[>] 0, AffineMap.lineMap p y r ∈ U :=
        AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
          (by simpa using hU.mem_nhds hpU)
      obtain ⟨r, hrU, hr⟩ := (hlocal.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      obtain ⟨hrD, hrR⟩ := fs9 p (by simp) y hy r ⟨hr.1, hr.2.le⟩
      have hrK : AffineMap.lineMap p y r ∈ K.space := by
        obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hrD.1
        exact K.convexHull_subset_space ha.1 hxa
      have hrne : AffineMap.lineMap p y r ≠ p := by simpa using hrD.2
      exact ⟨AffineMap.lineMap p y r, (hUB ⟨hrU, hrK⟩).resolve_left hrne, hrR⟩
  rw [← K.aYo p, ← himage]
  exact hB.image R (bFH.mono qPV)
theorem qPR
    {F : Type*} [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F] (hdim : 1 < Module.finrank ℝ F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) {d rim : Set E}
    (hd : c8 F d rim) (hdK : d ⊆ K.space)
    (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space)) :
    IsConnected (K.link p).space := by
  classical
  obtain ⟨_, C, hC, _, _, e, he, fq⟩ := hd
  obtain ⟨g, hg, heg⟩ := he.symm
  obtain ⟨f, hf, hef⟩ := he
  let z : F := e ⟨p, hpd.1⟩
  have hzC : z ∈ C := (e ⟨p, hpd.1⟩).property
  have hzint : z ∈ interior C := by
    by_contra hz
    exact hpd.2 ((fq ⟨p, hpd.1⟩).mpr ⟨subset_closure hzC, hz⟩)
  have hfmem (x : E) (hx : x ∈ d) : f x ∈ C := by
    rw [← hef ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hgmem (y : F) (hy : y ∈ C) : g y ∈ d := by
    rw [← heg ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hgf (x : E) (hx : x ∈ d) : g (f x) = x := by
    rw [← hef ⟨x, hx⟩, ← heg, e.symm_apply_apply]
  have hfg (y : F) (hy : y ∈ C) : f (g y) = y := by
    rw [← heg ⟨y, hy⟩, ← hef, e.apply_symm_apply]
  have hfp : f p = z := (hef ⟨p, hpd.1⟩).symm
  have hgz : g z = p := by rw [← hfp]; exact hgf p hpd.1
  have hpK : p ∈ K.space := K.vertices_subset_space hp
  have laZ : d ∈ 𝓝[K.space] p := by
    rw [← map_nhds_subtype_val (⟨p, hpK⟩ : K.space)]
    exact mem_of_superset (hopen.mem_nhds hpd) (fun _ hx => hx.1)
  have aaxB : 𝓝[d] p = 𝓝[K.space] p := by
    simpa only [inter_eq_left.mpr hdK] using nhdsWithin_inter_of_mem laZ
  have ab8 : (K.ags {p}).space ∈ 𝓝[K.space] p := by
    rw [← map_nhds_subtype_val (⟨p, hpK⟩ : K.space)]
    apply K.dto hK hp
    simp
  obtain ⟨U, hU, hpU, mGZ⟩ := mem_nhdsWithin.mp ab8
  have bK4 : ContinuousAt g z :=
    (hg.continuousOn z hzC).continuousAt (mem_interior_iff_mem_nhds.mp hzint)
  have l9p : g ⁻¹' U ∈ 𝓝 z :=
    bK4.preimage_mem_nhds (by simpa only [hgz] using hU.mem_nhds hpU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hzint) l9p)
  let B : Set E := g '' (Metric.ball z ε \ {z})
  have hconn : IsConnected (Metric.ball z ε \ {z}) := by
    simpa using (AffineSubspace.gRD
      (fun _ : Unit => affineSpan ℝ ({z} : Set F))
      (fun _ => by
        rw [direction_affineSpan, vectorSpan_singleton, finrank_bot]
        exact hdim)
      Metric.isOpen_ball (convex_ball z ε)
      ⟨z, Metric.mem_ball_self hε⟩).isConnected
  have cDu : IsConnected B :=
    hconn.image g (hg.continuousOn.mono (fun _ hy => (hball hy.1).1))
  have egr : B ⊆ (K.ags {p}).space \ {p} := by
    rintro x ⟨y, hy, rfl⟩
    have hyC := (hball hy.1).1
    refine ⟨mGZ ⟨(hball hy.1).2, hdK (hgmem y hyC)⟩, ?_⟩
    intro heq
    have heq' : g y = p := heq
    apply hy.2
    change y = z
    rw [← hfg y hyC, heq', hfp]
  have eJl : insert p B ∈ 𝓝[K.space] p := by
    rw [← aaxB]
    have hpre : f ⁻¹' Metric.ball z ε ∈ 𝓝[d] p :=
      (hf.continuousOn p hpd.1)
        (by simpa only [hfp] using Metric.ball_mem_nhds z hε)
    filter_upwards [hpre, self_mem_nhdsWithin] with x apn hxd
    by_cases hxp : x = p
    · exact Or.inl hxp
    · right
      refine ⟨f x, ⟨apn, ?_⟩, hgf x hxd⟩
      intro hxz
      apply hxp
      rw [← hgf x hxd, show f x = z from hxz, hgz]
  exact K.mGY hK cDu egr eJl
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem qMH
    {E F : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (M : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (f : E ≃ₜ F) (hf : K.n9 f)
    (hMs : M.space = f '' K.space)
    {d rim : Set E} {p : E}
    (hd : c8 (Fin 2 → ℝ) d rim) (hdK : d ⊆ K.space)
    (hpd : p ∈ d \ rim)
    (hopen : IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ rim))) :
    ∃ d' aWJ : Set F, c8 (Fin 2 → ℝ) d' aWJ ∧
      d' ⊆ M.space ∧ f p ∈ d' \ aWJ ∧
      IsOpen ((Subtype.val : M.space → F) ⁻¹' (d' \ aWJ)) := by
  have wL (y : F) (hy : y ∈ M.space) : f.symm y ∈ K.space := by
    obtain ⟨x, hx, rfl⟩ := hMs.subset hy
    simpa only [f.symm_apply_apply] using hx
  have hmem (T : Set E) (y : F) : y ∈ f '' T ↔ f.symm y ∈ T := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [f.symm_apply_apply] using hx
    · intro hy
      exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  refine ⟨f '' d, f '' rim,
    hd.aqT (hf.afb hK) hdK f.injective.injOn,
    (image_mono hdK).trans hMs.symm.subset,
    ⟨mem_image_of_mem f hpd.1, ?_⟩, ?_⟩
  · intro h
    exact hpd.2 (by simpa only [f.symm_apply_apply] using (hmem rim (f p)).mp h)
  · let back : M.space → K.space := fun y => ⟨f.symm y, wL y y.property⟩
    have e0s : Qi back :=
      (f.symm.continuous.comp continuous_subtype_val).subtype_mk _
    have heq : (Subtype.val : M.space → F) ⁻¹' (f '' d \ f '' rim) =
        back ⁻¹' ((Subtype.val : K.space → E) ⁻¹' (d \ rim)) := by
      ext y
      change ((y : F) ∈ f '' d ∧ (y : F) ∉ f '' rim) ↔
        (f.symm y ∈ d ∧ f.symm y ∉ rim)
      rw [hmem, hmem]
    rw [heq]
    exact hopen.preimage e0s
end Geometry.SimplicialComplex
end
section
open Set Module
namespace Geometry.SimplicialComplex
section Parents
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem qP0
    (K L : SimplicialComplex ℝ E) (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {a t u : Finset E} (ha : a ∈ L.faces) (ha3 : a.card = 3)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hat : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (t : Set E))
    (hau : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (u : Set E)) : t = u := by
  classical
  have aaxT : convexHull ℝ (a : Set E) ⊆ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull ht hu]
    exact subset_inter hat hau
  have hle := (L.indep ha).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ (a : Set E)).trans
      (aaxT.trans (convexHull_subset_affineSpan (s := ((t ∩ u : Finset E) : Set E)))))
  have a0p := hbound t ht
  have cOh := hbound u hu
  have hti : t ∩ u = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hui : t ∩ u = u := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hti.symm.trans hui
theorem aqi.qP1
    {K L : SimplicialComplex ℝ E} (hLK : L.aqi K)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s a : Finset E} (hs : s ∈ K.faces) (ha : a ∈ L.faces) (ha3 : a.card = 3)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxa : x ∈ convexHull ℝ (a : Set E)) :
    ∃! t : Finset E, t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t ∧
      convexHull ℝ (a : Set E) ⊆ convexHull ℝ (t : Set E) := by
  obtain ⟨t, ht, hat⟩ := hLK.bDU a ha
  have hle := (L.indep ha).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ (a : Set E)).trans
      (hat.trans (convexHull_subset_affineSpan (s := (t : Set E)))))
  have a0p := hbound t ht
  refine ⟨t, ⟨ht, by omega, K.aIr hs ht hxs (hat hxa), hat⟩,
    fun u hu => ?_⟩
  exact K.qP0 L hbound ha ha3 hu.1 ht hu.2.2.2 hat
end Parents
section aaxU
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
private theorem mG5
    (K : SimplicialComplex ℝ E) {t : Finset E}
    (ht : t ∈ K.faces) (ht3 : t.card = 3) :
    ∃ f : E →ᴬ[ℝ] (ℝ × ℝ), InjOn f (affineSpan ℝ (t : Set E)) := by
  let W := (affineSpan ℝ (t : Set E)).direction
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let e : W ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.ofFinrankEq _ _ (by
    simpa only [Module.finrank_prod, Module.finrank_self] using
      K.bzb ht ht3)
  let f : E →ᴬ[ℝ] (ℝ × ℝ) :=
    (e.toLinearMap.comp p).toContinuousLinearMap.toContinuousAffineMap
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  have hpxy : p x = p y := e.injective hxy
  let d : W := ⟨x - y, (affineSpan ℝ (t : Set E)).vsub_mem_direction hx hy⟩
  have hd : p (d : E) = d := LinearMap.congr_fun hp d
  have hd0 : d = 0 := by
    rw [← hd]
    change p (x - y) = 0
    rw [map_sub, hpxy, sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val hd0)
private theorem mG6
    (f : E →ᴬ[ℝ] (ℝ × ℝ)) {S : Set E}
    (hf : InjOn f (affineSpan ℝ S)) {x : E}
    (hx : x ∈ intrinsicInterior ℝ S) :
    f x ∈ intrinsicInterior ℝ (f '' S) := by
  rw [← intrinsicClosure_sdiff_intrinsicFrontier]
  refine ⟨subset_intrinsicClosure (mem_image_of_mem f (intrinsicInterior_subset hx)), ?_⟩
  intro cW
  have himage := f.toAffineMap.dtp S hf
  obtain ⟨y, hy, he⟩ := himage.subset cW
  have hyS : y ∈ affineSpan ℝ S := intrinsicClosure_subset_affineSpan
    (by rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy; exact hy.1)
  have hyx : y = x := hf hyS
    (subset_affineSpan ℝ _ (intrinsicInterior_subset hx)) he
  rw [hyx, ← intrinsicClosure_sdiff_intrinsicInterior] at hy
  exact hy.2 hx
theorem aaxV
    (K L : SimplicialComplex ℝ E)
    {r a b s t : Finset E} (hr : r ∈ L.faces)
    (ha : a ∈ L.faces) (hb : b ∈ L.faces)
    (hr2 : r.card = 2) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hra : r ⊆ a) (hrb : r ⊆ b) (hab : a ≠ b)
    (ht : t ∈ K.faces) (ht3 : t.card = 3) (hst : s ⊂ t)
    (hat : convexHull ℝ (a : Set E) ⊆ convexHull ℝ (t : Set E))
    (hbt : convexHull ℝ (b : Set E) ⊆ convexHull ℝ (t : Set E))
    {x : E} (hxr : x ∈ intrinsicInterior ℝ (convexHull ℝ (r : Set E)))
    (hxs : x ∈ convexHull ℝ (s : Set E)) : False := by
  classical
  obtain ⟨f, hfi⟩ := mG5 K ht ht3
  let N : SimplicialComplex ℝ E :=
    { faces := {u | u ∈ L.faces ∧
        convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t : Set E)}
      indep := fun hu => L.indep hu.1
      isRelLowerSet_faces := by
        intro u hu
        exact ⟨L.nonempty_of_mem_faces hu.1, fun v hv hne =>
          ⟨L.down_closed hu.1 hv hne, (convexHull_mono hv).trans hu.2⟩⟩
      inter_subset_convexHull := fun hu hv => L.inter_subset_convexHull hu.1 hv.1 }
  have hNs : N.space ⊆ convexHull ℝ (t : Set E) := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := mem_space_iff.mp hy
    exact hu.2 hyu
  have hNa : a ∈ N.faces := ⟨ha, hat⟩
  have hNb : b ∈ N.faces := ⟨hb, hbt⟩
  have hNr : r ∈ N.faces := ⟨hr, (convexHull_mono hra).trans hat⟩
  have hNi : InjOn f N.space := hfi.mono
    (hNs.trans (convexHull_subset_affineSpan (s := (t : Set E))))
  have hfN : N.n9 f := N.wY f
  let M := hfN.afc hNi
  have hmem (u : Finset E) (hu : u ∈ N.faces) : u.image f ∈ M.faces :=
    (hfN.aNm hNi (N.subset_space hu)).mpr hu
  have hcard (u : Finset E) (hu : u ∈ N.faces) : (u.image f).card = u.card :=
    Finset.card_image_iff.mpr (hNi.mono (N.subset_space hu))
  have mG7 : a.image f ≠ b.image f := by
    intro he
    apply hab
    apply Finset.coe_injective
    apply (hNi.image_eq_image_iff (N.subset_space hNa) (N.subset_space hNb)).mp
    exact (Finset.coe_image.symm.trans
      (congrArg (fun z : Finset (ℝ × ℝ) => (z : Set (ℝ × ℝ))) he)).trans Finset.coe_image
  have hfr : InjOn f (affineSpan ℝ (convexHull ℝ (r : Set E))) := by
    rw [affineSpan_convexHull]
    exact hfi.mono (affineSpan_le.mpr
      ((subset_convexHull ℝ (r : Set E)).trans
        (((convexHull_mono hra).trans hat).trans
          (convexHull_subset_affineSpan (s := (t : Set E))))))
  have aIa : f x ∈ intrinsicInterior ℝ (convexHull ℝ (r.image f : Set (ℝ × ℝ))) := by
    rw [Finset.coe_image, ← hfN.image_convexHull hNr]
    exact mG6 f hfr hxr
  have aga := M.iN1
    (by rw [hcard r hNr, hr2]; simp [Module.finrank_prod])
    (hmem a hNa) (hmem b hNb)
    (by rw [hcard a hNa, ha3]; simp [Module.finrank_prod])
    (by rw [hcard b hNb, hb3]; simp [Module.finrank_prod])
    (Finset.image_subset_image hra) (Finset.image_subset_image hrb) mG7 aIa
  have a6E (u : Finset E) (hu : u ∈ N.faces)
      (hut : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t : Set E)) :
      convexHull ℝ (u.image f : Set (ℝ × ℝ)) ⊆ f '' convexHull ℝ (t : Set E) := by
    rw [Finset.coe_image, ← hfN.image_convexHull hu]
    exact image_mono hut
  have mG8 : f x ∈ interior (f '' convexHull ℝ (t : Set E)) :=
    interior_mono (union_subset (a6E a hNa hat) (a6E b hNb hbt)) aga
  have hxf : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) :=
    (K.indep ht).bGV hst hxs
  have hfT : InjOn f (affineSpan ℝ (convexHull ℝ (t : Set E))) := by
    rwa [affineSpan_convexHull]
  have ag8 : f x ∈ frontier (f '' convexHull ℝ (t : Set E)) := by
    apply intrinsicFrontier_subset_frontier (𝕜 := ℝ)
    exact (f.toAffineMap.dtp _ hfT).symm.subset
      (mem_image_of_mem f hxf)
  exact ag8.2 mG8
omit [FiniteDimensional ℝ E] in
private theorem aaxW
    {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C)
    {ε : ℝ} (hε : 0 < ε) (A : AffineSubspace ℝ E)
    (hlocal : C ∩ Metric.ball x ε ⊆ A) : C ⊆ A := by
  have hxA : x ∈ A := hlocal ⟨hx, Metric.mem_ball_self hε⟩
  intro y hy
  obtain ⟨r, hr, ckX⟩ := Set.eBU
    (Metric.ball_mem_nhds (0 : E) hε) (y - x)
  let z := r • (y - x) + x
  have bgZ : z = AffineMap.lineMap x y r := by
    simp only [z, AffineMap.lineMap_apply_module]
    module
  have hzC : z ∈ C := bgZ.symm ▸
    hC.segment_subset hx hy (lineMap_mem_segment ℝ x y ⟨hr.1.le, hr.2⟩)
  have aYy : z ∈ Metric.ball x ε := by
    simpa only [z, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using ckX
  have hd := A.direction.smul_mem r⁻¹ (A.vsub_mem_direction (hlocal ⟨hzC, aYy⟩) hxA)
  have hd' : y - x ∈ A.direction := by
    simpa only [vsub_eq_sub, z, add_sub_cancel_right, inv_smul_smul₀ hr.1.ne'] using hd
  change y ∈ A
  simpa only [vadd_eq_add, sub_add_cancel] using A.vadd_mem_of_mem_direction hd' hxA
theorem aqi.aaxX
    {K L : SimplicialComplex ℝ E} (hLK : L.aqi K) (hL : L.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s r t : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (hr : r ∈ L.faces) (hr2 : r.card = 2)
    (ht : t ∈ K.faces) (ht3 : t.card = 3) (hst : s ⊆ t)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxr : x ∈ intrinsicInterior ℝ (convexHull ℝ (r : Set E))) :
    ∃ a : Finset E, a ∈ L.faces ∧ a.card = 3 ∧ r ⊆ a ∧
      convexHull ℝ (a : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  by_contra hnot
  obtain ⟨U, hU, hxU, e02⟩ := L.kdx hL x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let edges : Bool → Finset E := fun i => if i then s else r
  let planes : Bool → AffineSubspace ℝ E := fun i => affineSpan ℝ (edges i : Set E)
  have hcover : convexHull ℝ (t : Set E) ∩ Metric.ball x ε ⊆
      ⋃ i, (planes i : Set E) := by
    rintro y ⟨hyt, azk⟩
    obtain ⟨a, ha, hya⟩ := mem_space_iff.mp
      (hLK.aaN.symm.subset (K.convexHull_subset_space ht hyt))
    have hxa := e02 a ha ⟨y, hya, hball azk⟩
    have hra : r ⊆ a := L.aIr hr ha hxr hxa
    obtain ⟨v, hv, hav⟩ := hLK.bDU a ha
    have lo9 := Finset.card_le_card hra
    have cLP := (L.indep ha).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ (a : Set E)).trans
        (hav.trans (convexHull_subset_affineSpan (s := (v : Set E)))))
    have haup : a.card ≤ 3 := cLP.trans (hbound v hv)
    by_cases hac : a.card = 2
    · have aaxY : r = a := Finset.eq_of_subset_of_card_le hra (by omega)
      refine mem_iUnion.mpr ⟨false, ?_⟩
      change y ∈ affineSpan ℝ (r : Set E)
      exact convexHull_subset_affineSpan (s := (r : Set E)) (aaxY.symm ▸ hya)
    · have ha3 : a.card = 3 := by omega
      obtain ⟨v, ⟨hv, hv3, hsv, hav⟩, _⟩ :=
        hLK.qP1 hbound hs ha ha3 hxs hxa
      have hvt : v ≠ t := by
        intro he
        exact hnot ⟨a, ha, ha3, hra, he ▸ hav⟩
      have afyb : (v ∩ t).card ≤ 2 := by
        by_contra hn
        have hleft : v ∩ t = v :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hright : v ∩ t = t :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hvt (hleft.symm.trans hright)
      have hinter : s = v ∩ t :=
        Finset.eq_of_subset_of_card_le (Finset.subset_inter hsv hst) (by omega)
      have hys : y ∈ convexHull ℝ (s : Set E) := by
        rw [hinter, Finset.coe_inter, ← K.convexHull_inter_convexHull hv ht]
        exact ⟨hav hya, hyt⟩
      exact mem_iUnion.mpr ⟨true, convexHull_subset_affineSpan (s := (s : Set E)) hys⟩
  have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hst (intrinsicInterior_subset hxs)
  obtain ⟨i, hi⟩ := Convex.f6F
    ((convex_convexHull ℝ (t : Set E)).inter (convex_ball x ε))
    ⟨x, hxt, Metric.mem_ball_self hε⟩ planes hcover
  have oL := aaxW (convex_convexHull ℝ (t : Set E)) hxt hε
    (planes i) hi
  have hle := (K.indep ht).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ (t : Set E)).trans oL)
  have alO : (edges i).card = 2 := by cases i <;> assumption
  omega
theorem aqi.aaxJ
    {K L : SimplicialComplex ℝ E} (hLK : L.aqi K) (hL : L.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s r : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (hr : r ∈ L.faces) (hr2 : r.card = 2)
    {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxr : x ∈ intrinsicInterior ℝ (convexHull ℝ (r : Set E))) :
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard =
      {a : Finset E | a ∈ L.faces ∧ a.card = 3 ∧ r ⊆ a}.ncard := by
  classical
  let fine : Set (Finset E) := {a | a ∈ L.faces ∧ a.card = 3 ∧ r ⊆ a}
  have aXV (a : Finset E) (ha : a ∈ fine) :
      ∃ t : Finset E, t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t ∧
        convexHull ℝ (a : Set E) ⊆ convexHull ℝ (t : Set E) :=
    (hLK.qP1 hbound hs ha.1 ha.2.1 hxs
      (convexHull_mono ha.2.2 (intrinsicInterior_subset hxr))).exists
  choose parent bkd using aXV
  symm
  refine Set.ncard_congr parent (fun a ha => ?_) (fun a b ha hb he => ?_)
    (fun t ht => ?_)
  · exact ⟨(bkd a ha).1, (bkd a ha).2.1, (bkd a ha).2.2.1⟩
  · by_contra hab
    have hst : s ⊂ parent a ha := Finset.ssubset_iff_subset_ne.mpr
      ⟨(bkd a ha).2.2.1, fun h => by
        have hc := congrArg Finset.card h
        have hpc := (bkd a ha).2.1
        omega⟩
    exact K.aaxV L hr ha.1 hb.1 hr2
      ha.2.1 hb.2.1 ha.2.2 hb.2.2 hab (bkd a ha).1 (bkd a ha).2.1 hst
      (bkd a ha).2.2.2 (he.symm ▸ (bkd b hb).2.2.2)
      hxr (intrinsicInterior_subset hxs)
  · obtain ⟨a, ha, ha3, hra, hat⟩ := hLK.aaxX hL hbound
      hs hs2 hr hr2 ht.1 ht.2.1 ht.2.2 hxs hxr
    have mG9 : a ∈ fine := ⟨ha, ha3, hra⟩
    exact ⟨a, mG9, K.qP0 L hbound ha ha3
      (bkd a mG9).1 ht.1 (bkd a mG9).2.2.2 hat⟩
end aaxU
section aaxZ
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem aax0
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hs2 : s.card = 2) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {U : Set E} (hU : IsOpen (Subtype.val ⁻¹' U : Set K.space)) (hpU : p ∈ U)
    {bad : Set E} (hbad : bad.Finite) :
    ∃ x : E, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      x ∉ bad ∧ x ∈ U := by
  classical
  have hpK := K.convexHull_subset_space hs (intrinsicInterior_subset hp)
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hU
  have hpW : p ∈ W := hWU.symm.subset (show (⟨p, hpK⟩ : K.space) ∈
    Subtype.val ⁻¹' U from hpU)
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  have hex : ∃ w ∈ s, w ≠ p := by
    by_cases hup : u = p
    · refine ⟨v, hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      intro hvp
      exact huv (hup.trans hvp.symm)
    · exact ⟨u, hsuv.symm ▸ Finset.mem_insert_self _ _, hup⟩
  obtain ⟨w, hw, hwp⟩ := hex
  let S := convexHull ℝ (s : Set E)
  let P := affineSpan ℝ S
  let pP : P := ⟨p, subset_affineSpan ℝ S (intrinsicInterior_subset hp)⟩
  have hpP : pP ∈ interior (Subtype.val ⁻¹' S : Set P) := by
    obtain ⟨y, hy, he⟩ := mem_intrinsicInterior.mp hp
    have hyP : y = pP := Subtype.ext he
    exact hyP ▸ hy
  have hdir : w - p ∈ P.direction := P.vsub_mem_direction
    (subset_affineSpan ℝ S (subset_convexHull ℝ (s : Set E) hw)) pP.property
  let line : ℝ → P := fun r =>
    ⟨r • (w - p) + p, P.vadd_mem_of_mem_direction (P.direction.smul_mem r hdir) pP.property⟩
  let raw : ℝ → E := fun r => r • (w - p) + p
  have w8 : Qi line :=
    ((continuous_id.smul continuous_const).add continuous_const).subtype_mk _
  have z8 : Continuous raw := by fun_prop
  have hzero : line 0 = pP := by apply Subtype.ext; simp [line, pP]
  let V := line ⁻¹' interior (Subtype.val ⁻¹' S : Set P) ∩ raw ⁻¹' W
  have hV : IsOpen V := (isOpen_interior.preimage w8).inter (hW.preimage z8)
  have aNU : (0 : ℝ) ∈ V := by
    refine ⟨?_, ?_⟩
    · change line 0 ∈ interior (Subtype.val ⁻¹' S : Set P)
      rwa [hzero]
    · change raw 0 ∈ W
      simpa only [raw, zero_smul, zero_add] using hpW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds aNU)
  have mHa : Function.Injective raw := by
    intro a b hab
    change a • (w - p) + p = b • (w - p) + p at hab
    exact smul_left_injective ℝ (sub_ne_zero.mpr hwp) (add_right_cancel hab)
  have ctZ : (raw ⁻¹' bad).Finite := hbad.preimage mHa.injOn
  obtain ⟨r, hr, f5T⟩ := (Ioo_infinite hε).exists_notMem_finite ctZ
  have hrV : r ∈ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hr.1]
      using hr.2)
  have hxS : raw r ∈ intrinsicInterior ℝ S := ⟨line r, hrV.1, rfl⟩
  refine ⟨raw r, hxS, f5T, ?_⟩
  have hxK : raw r ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hxS)
  exact hWU.subset (show (⟨raw r, hxK⟩ : K.space) ∈ Subtype.val ⁻¹' W from hrV.2)
theorem aaxF
    (K L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hs2 : s.card = 2) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {U : Set E} (hU : IsOpen (Subtype.val ⁻¹' U : Set K.space)) (hpU : p ∈ U) :
    ∃ x : E, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      x ∉ L.vertices ∧ x ∈ U :=
  K.aax0 hs hs2 hp hU hpU
    (L.asy hL)
end aaxZ
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.isCompact
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) : Qm S := by
  have himage : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      exact ⟨z, z.property, (s.map_eq z).trans (congrArg Subtype.val hz)⟩
  rw [← himage]
  exact (isCompact_sphere (0 : V3) 1).image_of_continuousOn s.afd.continuousOn
theorem eZ1
    {X ι κ : Type*} [Qd X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} (S : κ → Set X)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j))) (i : κ) :
    ∃ O : Set X, IsOpen O ∧ S i ⊆ O ∧
      O ∩ (⋃ j, S j) = S i ∧ ∀ j, j ≠ i → Disjoint O (S j) := by
  let O := (⋃ j : {j : κ // j ≠ i}, S j.val)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite
      (fun j : {j : κ // j ≠ i} => (sS j.val).isCompact.isClosed)).isOpen_compl
  have hiO : S i ⊆ O := by
    intro x hx hn
    obtain ⟨j, hj⟩ := mem_iUnion.mp hn
    exact disjoint_left.mp (hdis (Ne.symm j.property)) hx hj
  have abZ (j : κ) (hji : j ≠ i) : Disjoint O (S j) := by
    apply disjoint_left.mpr
    intro x hx hj
    exact hx (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  refine ⟨O, hO, hiO, ?_, abZ⟩
  apply Subset.antisymm
  · rintro x ⟨xQ, hx⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (disjoint_left.mp (abZ j hji) xQ hj).elim
  · exact fun x hx => ⟨hiO hx, mem_iUnion.mpr ⟨i, hx⟩⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem qWM
    {E : Type*} [Qh E] {a t : Finset E}
    (hat : a ⊆ t) (ha : a.card = 2) (ht : t.card = 4) :
    ∃ s u : Finset E, s ≠ u ∧ a ⊆ s ∧ a ⊆ u ∧
      s ⊆ t ∧ u ⊆ t ∧ s.card = 3 ∧ u.card = 3 ∧
      ∀ b : Finset E, b ⊆ t → b.card = 3 → (a ⊆ b ↔ b = s ∨ b = u) := by
  have hdiff : (t \ a).card = 2 := by
    rw [Finset.card_sdiff_of_subset hat, ht, ha]
  obtain ⟨v, w, hvw, hpair⟩ := Finset.card_eq_two.mp hdiff
  have hv : v ∈ t \ a := hpair.symm ▸ (by simp)
  have hw : w ∈ t \ a := hpair.symm ▸ (by simp)
  have hvT := (Finset.mem_sdiff.mp hv).1
  have hvA := (Finset.mem_sdiff.mp hv).2
  have hwT := (Finset.mem_sdiff.mp hw).1
  have hwA := (Finset.mem_sdiff.mp hw).2
  refine ⟨insert v a, insert w a, ?_, Finset.subset_insert _ _,
    Finset.subset_insert _ _, Finset.insert_subset hvT hat,
    Finset.insert_subset hwT hat, ?_, ?_, ?_⟩
  · intro heq
    have h : v ∈ insert w a := heq ▸ Finset.mem_insert_self v a
    exact (Finset.mem_insert.mp h).elim hvw hvA
  · simp [hvA, ha]
  · simp [hwA, ha]
  · intro b hbt hb
    constructor
    · intro hab
      have hba : (b \ a).card = 1 := by
        rw [Finset.card_sdiff_of_subset hab, hb, ha]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hba
      have mL0 : z ∈ b \ a := hz.symm ▸ (by simp)
      have hzt : z ∈ t \ a := Finset.mem_sdiff.mpr
        ⟨hbt (Finset.mem_sdiff.mp mL0).1, (Finset.mem_sdiff.mp mL0).2⟩
      have hbz : b = insert z a := by
        ext x
        constructor
        · intro hxb
          by_cases hxa : x ∈ a
          · exact Finset.mem_insert_of_mem hxa
          · have hxd : x ∈ b \ a := Finset.mem_sdiff.mpr ⟨hxb, hxa⟩
            rw [hz] at hxd
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hxd))
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hxa
          · exact (Finset.mem_sdiff.mp mL0).1
          · exact hab hxa
      rw [hpair] at hzt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzt
      rcases hzt with rfl | rfl
      · exact Or.inl hbz
      · exact Or.inr hbz
    · rintro (rfl | rfl) <;> exact Finset.subset_insert _ _
theorem aaQV
    {E X : Type*} [Qb E] [Qe ℝ E] [Qh E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {a t : Finset E} (haK : a ∈ K.faces) (htK : t ∈ K.faces)
    (hat : a ⊆ t) (ha : a.card = 2) (ht : t.card = 4)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E))) :
    ∃ s u : Finset E, s ≠ u ∧ s ∈ K.faces ∧ u ∈ K.faces ∧
      a ⊆ s ∧ a ⊆ u ∧ s ⊆ t ∧ u ⊆ t ∧ s.card = 3 ∧ u.card = 3 ∧
      ∀ b : Finset E, b ⊆ t → b.card = 3 →
        (g x ∈ g '' convexHull ℝ (b : Set E) ↔ b = s ∨ b = u) := by
  obtain ⟨s, u, hsu, has, hau, hst, hut, hs, hu, q7⟩ :=
    qWM hat ha ht
  have hsK : s ∈ K.faces := K.down_closed htK hst (Finset.card_pos.mp (by omega))
  have huK : u ∈ K.faces := K.down_closed htK hut (Finset.card_pos.mp (by omega))
  refine ⟨s, u, hsu, hsK, huK, has, hau, hst, hut, hs, hu, ?_⟩
  intro b hbt hb
  have hbK : b ∈ K.faces := K.down_closed htK hbt (Finset.card_pos.mp (by omega))
  rw [← q7 b hbt hb]
  constructor
  · rintro ⟨y, hy, heq⟩
    have hyx : y = x := hgi (K.convexHull_subset_space hbK hy)
      (K.convexHull_subset_space haK (intrinsicInterior_subset hx)) heq
    exact K.aIr haK hbK hx (hyx ▸ hy)
  · intro hab
    exact mem_image_of_mem g (convexHull_mono hab (intrinsicInterior_subset hx))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem dgI
    {E : Type*} [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (hind : Qn ℝ ((↑) : s → E)) (hcard : s.card = 4) :
    c8 (Fin 3 → ℝ) (convexHull ℝ (s : Set E))
      (intrinsicFrontier ℝ (convexHull ℝ (s : Set E))) := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (P := Fin 3 → ℝ) (ι := s) (by simpa using hcard)
  let F₀ : (Fin 3 → ℝ) →ᵃ[ℝ] E :=
    (Fintype.linearCombination ℝ (Subtype.val : s → E)).toAffineMap.comp b.coords
  let F : (Fin 3 → ℝ) →ᴬ[ℝ] E := ⟨F₀,F₀.continuous_of_finiteDimensional⟩
  have hF (i : s) : F (b i) = (i : E) := by
    simp [F,F₀,Fintype.linearCombination_apply,AffineBasis.coords_apply,AffineBasis.coord_apply]
  let r : E → (Fin 3 → ℝ) := fun x => if hx : x ∈ s then b ⟨x,hx⟩ else 0
  obtain ⟨R,hR⟩ := hind.eBT r
  have hRi (i : s) : R i = b i := by simpa [r,i.property] using hR i.property
  have hRF : R.toAffineMap.comp F.toAffineMap = AffineMap.id ℝ (Fin 3 → ℝ) := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨i,rfl⟩
    change R (F (b i)) = b i
    rw [hF,hRi]
  have hleft : Function.LeftInverse R F := fun x => congrArg (fun a => a x) hRF
  let u : Finset (Fin 3 → ℝ) := Finset.univ.image b
  have hu : (u : Set (Fin 3 → ℝ)) = range b := by simp [u]
  have hui : Qn ℝ ((↑) : u → (Fin 3 → ℝ)) := by
    change Qn ℝ ((↑) : ↥(u : Set (Fin 3 → ℝ)) → (Fin 3 → ℝ))
    rw [hu]
    exact b.ind.range
  let Δ := convexHull ℝ (u : Set (Fin 3 → ℝ))
  have hspan : affineSpan ℝ Δ = ⊤ := by
    dsimp only [Δ]
    rw [affineSpan_convexHull,hu,b.tot]
  have hΔne : (interior Δ).Nonempty :=
    (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  have am4 : F '' (u : Set (Fin 3 → ℝ)) = (s : Set E) := by
    rw [hu]
    apply Subset.antisymm
    · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
      exact hF i ▸ i.property
    · intro x hx
      exact ⟨b ⟨x,hx⟩,mem_range_self _,hF ⟨x,hx⟩⟩
  have htarget : F '' Δ = convexHull ℝ (s : Set E) :=
    (F.toAffineMap.image_convexHull _).trans (congrArg (convexHull ℝ) am4)
  have fq : intrinsicFrontier ℝ Δ = frontier Δ := by
    let H : (affineSpan ℝ Δ : Set (Fin 3 → ℝ)) ≃ₜ (Fin 3 → ℝ) :=
      (Homeomorph.setCongr (show (affineSpan ℝ Δ : Set (Fin 3 → ℝ)) = univ by
        rw [hspan]; rfl)).trans (Homeomorph.Set.univ _)
    change H '' frontier (H ⁻¹' Δ) = frontier Δ
    rw [H.image_frontier,H.surjective.image_preimage]
  have cW : F '' frontier Δ = intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    have h := F.toAffineMap.dtp Δ hleft.injective.injOn
    change intrinsicFrontier ℝ (F '' Δ) = F '' intrinsicFrontier ℝ Δ at h
    rw [htarget,fq] at h
    exact h.symm
  have oq := (qWy u hui hΔne).affine_image F hleft.injective.injOn
  change c8 (Fin 3 → ℝ) (F '' Δ) (F '' frontier Δ) at oq
  rwa [htarget,cW] at oq
end PoincareMT.aY
end
section
open Set Geometry
open scoped BigOperators
namespace PoincareMT.aY.aeQ
theorem aaUd
    {E ι : Type*} [Qb E] [Qe ℝ E] [Fintype ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (C D : ι → SimplicialComplex ℝ E)
    (hC : ∀ i, (C i).faces ⊆ K.faces)
    (hcover : ∀ s ∈ K.faces, ∃ i, s ∈ (C i).faces)
    (kS : ∀ i s, s ∈ (D i).faces ↔
      s ∈ (C i).faces ∧ ∃ j, j ≠ i ∧ s ∈ (C j).faces)
    (iP0 : ∀ s ∈ K.faces, ∀ i j k,
      s ∈ (C i).faces → s ∈ (C j).faces → s ∈ (C k).faces →
      i = j ∨ i = k ∨ j = k) :
    2 * K.aiu =
      ∑ i, (2 * (C i).aiu - (D i).aiu) := by
  classical
  have hsum (L : SimplicialComplex ℝ E) (hL : L.faces ⊆ K.faces) :
      L.aiu = ∑ s ∈ hK.toFinset,
        if s ∈ L.faces then SimplicialComplex.iP9 s else 0 := by
    rw [L.gS8 (hK.subset hL),← Finset.sum_filter]
    congr 1
    ext s
    simp only [Set.Finite.mem_toFinset,Finset.mem_filter]
    exact ⟨fun hs => ⟨hL hs,hs⟩,fun hs => hs.2⟩
  have hD (i : ι) : (D i).faces ⊆ K.faces := fun s hs =>
    hC i ((kS i s).mp hs).1
  simp_rw [hsum _ (hC _),hsum _ (hD _),Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [K.gS8 hK,Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hsK : s ∈ K.faces := hK.mem_toFinset.mp hs
  obtain ⟨i,hi⟩ := hcover s hsK
  by_cases abZ : ∃ j, j ≠ i ∧ s ∈ (C j).faces
  · obtain ⟨j,hji,hj⟩ := abZ
    have hmem (k : ι) : s ∈ (C k).faces ↔ k = i ∨ k = j := by
      constructor
      · intro hk
        rcases iP0 s hsK i j k hi hj hk with h | h | h
        · exact (hji h.symm).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl) <;> assumption
    have hDc (k : ι) : s ∈ (D k).faces ↔ k = i ∨ k = j := by
      rw [kS k s,hmem k]
      constructor
      · exact And.left
      · intro hk
        refine ⟨hk,?_⟩
        rcases hk with rfl | rfl
        · exact ⟨j,hji,hj⟩
        · exact ⟨i,Ne.symm hji,hi⟩
    simp_rw [hmem,hDc]
    have cQ := Finset.sum_subset (s₁ := {i,j}) (s₂ := Finset.univ)
      (f := fun k => 2 * (if k = i ∨ k = j then SimplicialComplex.iP9 s else 0) -
        if k = i ∨ k = j then SimplicialComplex.iP9 s else 0)
      (Finset.subset_univ _) (by
        intro k _ hk
        have hn : k ≠ i ∧ k ≠ j := by simpa using hk
        simp [hn.1,hn.2])
    rw [← cQ]
    simp only [Finset.sum_pair (Ne.symm hji),true_or,ite_true,or_true]
    ring
  · have hmem (k : ι) : s ∈ (C k).faces ↔ k = i := by
      constructor
      · intro hk
        by_contra hki
        exact abZ ⟨k,hki,hk⟩
      · rintro rfl
        exact hi
    have hDc (k : ι) : s ∉ (D k).faces := by
      rintro hk
      obtain ⟨hk,j,hjk,hj⟩ := (kS k s).mp hk
      exact hjk ((hmem j).mp hj |>.trans ((hmem k).mp hk).symm)
    simp_rw [hmem,if_neg (hDc _),sub_zero]
    simp
end PoincareMT.aY.aeQ
end
section
open Set
namespace aH4
noncomputable def clip (r t : ℝ) : ℝ := max (-r) (min t r)
noncomputable def height (r t : ℝ) : ℝ :=
  t - 2 * clip r t + clip (2 * r) t
noncomputable def displacement (r t : ℝ) : ℝ := t - height r t
theorem kqr {r t : ℝ} (ht : t ∈ Icc (-r) r) : clip r t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]
theorem nbG {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) : clip r t = r := by
  rw [clip, min_eq_right ht, max_eq_right (by linarith)]
theorem nbH {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ -r) :
    clip r t = -r := by
  rw [clip, min_eq_left (by linarith), max_eq_left ht]
theorem gdF {r t : ℝ} (hr : 0 ≤ r) (ht : t ∈ Icc (-r) r) :
    height r t = 0 := by
  rw [height, kqr ht, kqr (show t ∈ Icc (-(2 * r)) (2 * r) by
    constructor <;> linarith [ht.1, ht.2])]
  ring
theorem acal {r t : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Icc r (2 * r)) : height r t = 2 * t - 2 * r := by
  rw [height, nbG hr ht.1,
    kqr (show t ∈ Icc (-(2 * r)) (2 * r) by
      exact ⟨by linarith [ht.1], ht.2⟩)]
  ring
theorem acam {r t : ℝ} (hr : 0 ≤ r)
    (ht : t ∈ Icc (-(2 * r)) (-r)) : height r t = 2 * t + 2 * r := by
  rw [height, nbH hr ht.2,
    kqr (show t ∈ Icc (-(2 * r)) (2 * r) by
      exact ⟨ht.1, by linarith [ht.2]⟩)]
  ring
theorem rtV {r t : ℝ} (hr : 0 ≤ r) (ht : 2 * r ≤ t) :
    height r t = t := by
  rw [height, nbG hr (by linarith), nbG (by linarith) ht]
  ring
theorem rtW {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ -(2 * r)) :
    height r t = t := by
  rw [height, nbH hr (by linarith), nbH (by linarith) ht]
  ring
theorem acan {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ height r t ∧ height r t ≤ t ∧
      0 ≤ displacement r t ∧ displacement r t ≤ r := by
  dsimp only [displacement]
  by_cases htr : t ≤ r
  · rw [gdF hr ⟨by linarith, htr⟩]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · by_cases i1q : t ≤ 2 * r
    · rw [acal hr ⟨le_of_not_ge htr, i1q⟩]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [rtV hr (le_of_not_ge i1q)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
theorem acao {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ 0) :
    height r t ≤ 0 ∧ t ≤ height r t ∧
      -r ≤ displacement r t ∧ displacement r t ≤ 0 := by
  dsimp only [displacement]
  by_cases htr : -r ≤ t
  · rw [gdF hr ⟨htr, by linarith⟩]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · by_cases i1q : -(2 * r) ≤ t
    · rw [acam hr ⟨i1q, le_of_not_ge htr⟩]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [rtW hr (le_of_not_ge i1q)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
theorem nbF {r t : ℝ} (hr : 0 ≤ r)
    (ht : 2 * r ≤ |t|) : displacement r t = 0 := by
  rcases le_abs.mp ht with h | h
  · rw [displacement, rtV hr h, sub_self]
  · rw [displacement, rtW hr (by linarith), sub_self]
theorem rtX (r : ℝ) : Qi (clip r) := by
  unfold clip
  fun_prop
theorem eA6 (r : ℝ) : Qi (height r) := by
  exact (continuous_id.sub (continuous_const.mul (rtX r))).add
    (rtX (2 * r))
theorem rtO (r : ℝ) : Qi (displacement r) :=
  continuous_id.sub (eA6 r)
end aH4
end
section
open Set
namespace Geometry
variable {E F X ι : Type*}
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
  [Qd X]
theorem iOw
    (e : ι → Qa X F)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (c : Qa X F)
    (lV : ∀ i, c.symm.trans (e i) ∈ jz F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : fF f K.space)
    (himage : MapsTo f K.space c.target) :
    e5 e (c.symm ∘ f) K.space := by
  have hfc : ContinuousOn (c.symm ∘ f) K.space :=
    c.symm.continuousOn.comp hf.continuousOn himage
  refine ⟨hfc, ?_⟩
  intro x
  obtain ⟨i, hxi⟩ := hcover (c.symm (f x))
  let O : Set K.space := (fun y => c.symm (f y)) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hfc.domRestrict
  obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNO⟩ :=
    K.a7f hK x hO hxi
  have hNi : MapsTo (c.symm ∘ f) N.space (e i).source := by
    intro y hy
    exact hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)
  have apo := ((aTW F _).mp (lV i)).1
  have oA := apo.afH
    (hf.restrict N hN hNK) (fun y hy => ⟨himage (hNK hy), hNi hy⟩)
  exact ⟨i, N, V, hN, hNK, hV, hxV, hVN, hNi, oA⟩
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E X V : Type*} [Qb E] [Qe ℝ E]
  [Qh E] [Qd X] [Qd V]
theorem dgd
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set X} (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpC : (g p : X) ∈ interior C)
    (B : Qa X V)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source) :
    InjOn (fun z => B (g z)) (K.jZ p).space ∧
      (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ B.source ∧
        O ⊆ (fun z => (g z : X)) '' (K.jZ p).space) ∧
      B (g p) ∈ interior ((fun z => B (g z)) '' (K.jZ p).space) := by
  obtain ⟨hinj, U, hU, hpU, hUB, hUC⟩ :=
    K.gRz hK H g hg hp B hsource
  let O := U ∩ interior C
  have hO : IsOpen O := hU.inter isOpen_interior
  have hpO : (g p : X) ∈ O := ⟨hpU, hpC⟩
  have hOB : O ⊆ B.source := fun _ hx => hUB hx.1
  have hOS : O ⊆ (fun z => (g z : X)) '' (K.jZ p).space :=
    fun _ hx => hUC ⟨hx.1, interior_subset hx.2⟩
  refine ⟨hinj, ⟨O, hO, hpO, hOB, hOS⟩, ?_⟩
  have himage : B '' O ⊆ (fun z => B (g z)) '' (K.jZ p).space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hOS hx
    exact ⟨z, hz, congrArg B hzx⟩
  exact interior_maximal himage (B.isOpen_image_of_subset_source hO hOB)
    (mem_image_of_mem B hpO)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qb E] [Qe ℝ E]
  [Qh E] [Qd X]
theorem abZL
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S M : Set X} (H : K.space ≃ₜ S) (g : E → X)
    (hH : ∀ z : K.space, (H z : X) = g z)
    (hB : ∀ z ∈ K.space, g z ∈ M ↔ z ∈ B.space)
    (abp : ∀ p ∈ K.vertices, ∃ T : Qa X V3,
      MapsTo g (K.jZ p).space T.source ∧
      (K.jZ p).n9 (fun z => T (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ S → (y ∈ M ↔ psi (T y) = 0))) :
    ∀ p ∈ K.vertices, ∃ (f : E → V2) (V : Set V2),
      (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
      IsOpen V ∧ f p ∈ V ∧
      ((V ⊆ f '' (K.jZ p).space ∧ Disjoint (K.jZ p).space B.space) ∨
        ∃ (ell : V2 →ᴬ[ℝ] ℝ) (v : V2), ell.contLinear v = 1 ∧
          V ∩ {z | 0 ≤ ell z} ⊆ f '' (K.jZ p).space ∧
          f '' (K.jZ p).space ⊆ {z | 0 ≤ ell z} ∧
          ∀ x ∈ (K.jZ p).space, x ∈ B.space ↔ ell (f x) = 0) := by
  intro p hp
  obtain ⟨T, hsource, n8, ayi⟩ := abp p hp
  have hsub : (K.jZ p).space ⊆ K.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have hgS (x : E) (hx : x ∈ K.space) : g x ∈ S := by
    rw [← hH ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  rcases ayi with ⟨ell, v, hv, hlocal, hdis⟩ |
    ⟨ell, psi, u, v, hu, hv, huv, hlocal, hmark⟩
  · have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h, LinearMap.zero_apply] at hval
      exact zero_ne_one hval
    obtain ⟨a, r, hra, har, haz⟩ :=
      ell.toAffineMap.ccX (F := V2) hell (by simp)
    obtain ⟨hf, hi, V, hV, hpV, amm, _⟩ :=
      gSS K hK H g hH hp T hsource n8 ell a r hra har haz
        univ (by intro y hy; simpa only [mem_univ, and_true] using hlocal y hy)
    refine ⟨fun z => r (T (g z)), V, hf, hi, hV, hpV, Or.inl ⟨?_, ?_⟩⟩
    · simpa only [inter_univ] using amm
    · apply disjoint_left.mpr
      intro x hx hxB
      exact disjoint_left.mp hdis (hsource hx) ((hB x (hsub hx)).mpr hxB)
  · have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h, LinearMap.zero_apply] at hval
      exact zero_ne_one hval
    obtain ⟨a, r, hra, har, haz⟩ :=
      ell.toAffineMap.ccX (F := V2) hell (by simp)
    obtain ⟨w, hw⟩ := mLK ell psi u v
      hu hv huv a r har haz
    have bbJ (y : X) (hy : y ∈ T.source) :
        y ∈ S ↔ ell (T y) = 0 ∧ r (T y) ∈ {z | 0 ≤ (psi.comp a) z} := by
      rw [hlocal y hy]
      constructor <;> intro h
      · exact ⟨h.1, by change 0 ≤ psi (a (r (T y))); rw [har h.1]; exact h.2⟩
      · refine ⟨h.1, ?_⟩
        have hh : 0 ≤ psi (a (r (T y))) := h.2
        simpa only [har h.1] using hh
    obtain ⟨hf, hi, V, hV, hpV, amm, kF⟩ :=
      gSS K hK H g hH hp T hsource n8 ell a r hra har haz
        {z | 0 ≤ (psi.comp a) z} bbJ
    refine ⟨fun z => r (T (g z)), V, hf, hi, hV, hpV,
      Or.inr ⟨psi.comp a, w, hw, amm, kF, ?_⟩⟩
    intro x hx
    have hz := ((hlocal (g x) (hsource hx)).mp (hgS x (hsub hx))).1
    change x ∈ B.space ↔ psi (a (r (T (g x)))) = 0
    rw [har hz, ← hmark (g x) (hsource hx) (hgS x (hsub hx))]
    exact (hB x (hsub hx)).symm
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem abZu
    {E F V X ι : Type*}
    [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
    [Qb V] [Qe ℝ V] [Qd X]
    (e : ι → Qa X V)
    {P : Set E} {T : Set F} {S : Set X}
    (A : P ≃ₜ T) (hA : A.f8) (aHC : T ≃ₜ S)
    (g : F → X) (hg : e5 e g T)
    (hvalue : ∀ x : T, (aHC x : X) = g x) :
    ∃ q : E → X, e5 e q P ∧
      ∀ x : P, ((A.trans aHC) x : X) = q x := by
  obtain ⟨a, ha, hAv⟩ := hA
  obtain ⟨K, hK, hKs, q7⟩ := ha
  have hmap : MapsTo a K.space T := by
    intro x hx
    rw [← hAv ⟨x, hKs.subset hx⟩]
    exact (A ⟨x, hKs.subset hx⟩).property
  have hcomp := hg.afH K hK
    ⟨K, hK, rfl, q7⟩ hmap
  refine ⟨g ∘ a, hKs ▸ hcomp, ?_⟩
  intro x
  exact (hvalue (A x)).trans (congrArg g (hAv x))
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
local notation "E" => ((ℝ × ℝ) × ℝ)
theorem nfk {H : E ≃ₜ E} {r c : ℝ}
    (hval : ∀ p, H p = (p.1, p.2 + c * bnL r p)) :
    H '' {p : E | p.2 = 0} =
      {p : E | p.2 = c * bnL r (p.1, 0)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change (H q).2 = c * bnL r ((H q).1, 0)
    have hq' : q.2 = 0 := hq
    rw [hval]
    change q.2 + c * bnL r q = c * bnL r (q.1, 0)
    rw [hq', zero_add]
    congr 2
    exact Prod.ext rfl hq'
  · intro hp
    refine ⟨(p.1, 0), rfl, ?_⟩
    rw [hval]
    apply Prod.ext
    · rfl
    · exact (zero_add _).trans hp.symm
theorem acs9 (r : ℝ)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    fF (fun p : E => bnL r (p.1, 0)) K.space := by
  let x := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  let y := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  have hx := (K.wY x).afb hK
  have hy := (K.wY y).afb hK
  have hnx := (K.wY (-x)).afb hK
  have hny := (K.wY (-y)).afb hK
  have hn : fF (fun p : E => ‖p.1‖) K.space := by
    apply ((hx.max hnx).max (hy.max hny)).congr
    intro p _
    change max (max p.1.1 (-p.1.1)) (max p.1.2 (-p.1.2)) = ‖p.1‖
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg]
  have hr := (K.wY (ContinuousAffineMap.const ℝ E r)).afb hK
  apply (hr.sub hn).cdm.congr
  intro p _
  have hp : ‖(p.1, (0 : ℝ))‖ = ‖p.1‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg p.1)]
  change max 0 (r - ‖p.1‖) = max 0 (r - ‖(p.1, (0 : ℝ))‖)
  rw [hp]
end PoincareMT.aY.bh9
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
private theorem acny
    {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C)
    {ε : ℝ} (hε : 0 < ε) (A : AffineSubspace ℝ E)
    (hlocal : C ∩ Metric.ball x ε ⊆ A) : C ⊆ A := by
  have hxA : x ∈ A := hlocal ⟨hx, Metric.mem_ball_self hε⟩
  intro y hy
  obtain ⟨r, hr, ckX⟩ := Set.eBU
    (Metric.ball_mem_nhds (0 : E) hε) (y - x)
  let z := r • (y - x) + x
  have bgZ : z = AffineMap.lineMap x y r := by
    simp only [z, AffineMap.lineMap_apply_module]
    module
  have hzC : z ∈ C := bgZ.symm ▸
    hC.segment_subset hx hy (lineMap_mem_segment ℝ x y ⟨hr.1.le, hr.2⟩)
  have aYy : z ∈ Metric.ball x ε := by
    simpa only [z, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero] using ckX
  have hd := A.direction.smul_mem r⁻¹ (A.vsub_mem_direction (hlocal ⟨hzC, aYy⟩) hxA)
  have hd' : y - x ∈ A.direction := by
    simpa only [vsub_eq_sub, z, add_sub_cancel_right, inv_smul_smul₀ hr.1.ne'] using hd
  change y ∈ A
  simpa only [vadd_eq_add, sub_add_cancel] using A.vadd_mem_of_mem_direction hd' hxA
theorem acnx
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (oD : L.space = K.space) {n : ℕ}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = n ∧ s ⊆ t) :
    ∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = n ∧ s ⊆ t := by
  classical
  have fY4 : ∀ s ∈ K.faces, s.card ≤ n := by
    intro s hs
    obtain ⟨t, _, htc, hst⟩ := hpure s hs
    exact htc ▸ Finset.card_le_card hst
  have eUP : ∀ s ∈ L.faces, s.card ≤ n := by
    intro s hs
    exact L.dta K hK hs
      ((L.convexHull_subset_space hs).trans oD.subset) fY4
  intro s hs
  obtain ⟨x, hxs⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
    (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp
    (oD.subset (L.convexHull_subset_space hs (intrinsicInterior_subset hxs)))
  obtain ⟨t, ht, htc, hat⟩ := hpure a ha
  have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hat hxa
  obtain ⟨U, hU, hxU, e02⟩ := L.kdx hL x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  by_contra hnot
  let A : Set (Finset E) := {a | a ∈ L.faces ∧ s ⊆ a}
  have hA : A.Finite := hL.subset fun _ ha => ha.1
  let : Finite A := hA.to_subtype
  let planes : A → AffineSubspace ℝ E := fun a => affineSpan ℝ (a.val : Set E)
  have hcover : convexHull ℝ (t : Set E) ∩ Metric.ball x ε ⊆
      ⋃ a, (planes a : Set E) := by
    rintro y ⟨hyt, azk⟩
    obtain ⟨a, ha, hya⟩ := mem_space_iff.mp
      (oD.symm.subset (K.convexHull_subset_space ht hyt))
    have hxa := e02 a ha ⟨y, hya, hball azk⟩
    have hsa := L.aIr hs ha hxs hxa
    exact mem_iUnion.mpr ⟨⟨a, ha, hsa⟩, convexHull_subset_affineSpan _ hya⟩
  obtain ⟨a, ha⟩ := Convex.f6F
    ((convex_convexHull ℝ (t : Set E)).inter (convex_ball x ε))
    ⟨x, hxt, Metric.mem_ball_self hε⟩ planes hcover
  have oL := acny (convex_convexHull ℝ (t : Set E))
    hxt hε (planes a) ha
  have hle := (K.indep ht).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ (t : Set E)).trans oL)
  have heq : a.val.card = n := Nat.le_antisymm (eUP a.val a.property.1)
    (htc ▸ hle)
  exact hnot ⟨a.val, a.property.1, heq, a.property.2⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.e5p
theorem acml
    {E F V W D : Type*}
    [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
    [Qb V] [Qe ℝ V] [FiniteDimensional ℝ V]
    [Qb W] [Qe ℝ W] [FiniteDimensional ℝ W]
    [Qb D] [Qe ℝ D] [FiniteDimensional ℝ D]
    {s base top ann rim : Set E} {t Base Top Ann Rim : Set F}
    (hs : c8 V s (ann ∪ (base ∪ top)))
    (ht : c8 W t (Ann ∪ (Base ∪ Top)))
    (htop : c8 D top rim) (hTop : c8 D Top Rim)
    (kS : top ∩ ann = rim) (cJ4 : Top ∩ Ann = Rim)
    (hdis : Disjoint top base) (bc2 : Disjoint Top Base)
    (b : base ≃ₜ Base) (hb : b.f8)
    (a : ann ≃ₜ Ann) (ha : a.f8)
    (adq : ∀ x : base, (x : E) ∈ ann ↔ (b x : F) ∈ Ann)
    (hagree : ∀ x (hx : x ∈ base) (hy : x ∈ ann), (b ⟨x,hx⟩ : F) = a ⟨x,hy⟩)
    (lW : ∀ x : ann, (x : E) ∈ rim ↔ (a x : F) ∈ Rim) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : base, (H ⟨x,hs.1 (Or.inr (Or.inl x.property))⟩ : F) = b x) ∧
      (∀ x : ann, (H ⟨x,hs.1 (Or.inl x.property)⟩ : F) = a x) ∧
      (∀ x : s, (x : E) ∈ top ↔ (H x : F) ∈ Top) ∧
      (∀ x : s, (x : E) ∈ base ↔ (H x : F) ∈ Base) ∧
      ∀ x : s, (x : E) ∈ ann ↔ (H x : F) ∈ Ann := by
  obtain ⟨G,hG,hGb,hGa⟩ := Homeomorph.a8h b a hb ha adq hagree
  have acmx := G.aH0 a subset_union_right subset_union_right
    (fun x ↦ Subtype.ext (hGa x))
  have nZ : top ∩ (base ∪ ann) = rim := by
    rw [inter_union_distrib_left,hdis.inter_eq,empty_union,kS]
  have cpv : Top ∩ (Base ∪ Ann) = Rim := by
    rw [inter_union_distrib_left,bc2.inter_eq,empty_union,cJ4]
  have hmem (x : (base ∪ ann : Set E)) : (x : E) ∈ rim ↔ (G x : F) ∈ Rim := by
    by_cases hx : (x : E) ∈ ann
    · have hv := hGa ⟨x,hx⟩
      change (G x : F) = (a ⟨x,hx⟩ : F) at hv
      rw [hv]
      exact lW ⟨x,hx⟩
    · have hr : rim ⊆ ann := kS.symm.subset.trans inter_subset_right
      have hR : Rim ⊆ Ann := cJ4.symm.subset.trans inter_subset_right
      exact iff_of_false (fun h ↦ hx (hr h))
        (fun h ↦ hx ((acmx x).mpr (hR h)))
  obtain ⟨B,hB,hBG,dxS,_⟩ := htop.dgR
    hTop nZ cpv G hG hmem
  have hsource : top ∪ (base ∪ ann) = ann ∪ (base ∪ top) := by ac_rfl
  have htarget : Top ∪ (Base ∪ Ann) = Ann ∪ (Base ∪ Top) := by ac_rfl
  let C := (Homeomorph.setCongr hsource.symm).trans
    (B.trans (Homeomorph.setCongr htarget))
  have hC : C.f8 := hB.setCongr hsource htarget
  obtain ⟨H,hH,hHC,_⟩ := hs.exists_extension ht C hC
  have hHb (x : base) : (H ⟨x,hs.1 (Or.inr (Or.inl x.property))⟩ : F) = b x := by
    have h := congrArg Subtype.val (hHC ⟨x,Or.inr (Or.inl x.property)⟩)
    exact h.trans ((congrArg Subtype.val (hBG ⟨x,Or.inl x.property⟩)).trans (hGb x))
  have hHa (x : ann) : (H ⟨x,hs.1 (Or.inl x.property)⟩ : F) = a x := by
    have h := congrArg Subtype.val (hHC ⟨x,Or.inl x.property⟩)
    exact h.trans ((congrArg Subtype.val (hBG ⟨x,Or.inr x.property⟩)).trans (hGa x))
  have ibg : top ⊆ ann ∪ (base ∪ top) := subset_union_right.trans subset_union_right
  have ryp : Top ⊆ Ann ∪ (Base ∪ Top) := subset_union_right.trans subset_union_right
  have eWy (x : (ann ∪ (base ∪ top) : Set E)) :
      (x : E) ∈ top ↔ (C x : F) ∈ Top := dxS ⟨x,hsource.symm.subset x.property⟩
  let Ctop := C.aqz ibg ryp eWy
  refine ⟨H,hH,hHb,hHa,?_,?_,?_⟩
  · exact H.aH0 Ctop (ibg.trans hs.1) (ryp.trans ht.1)
      (fun x ↦ hHC ⟨x,ibg x.property⟩)
  · exact H.aH0 b (fun _ hx ↦ hs.1 (Or.inr (Or.inl hx)))
      (fun _ hx ↦ ht.1 (Or.inr (Or.inl hx))) (fun x ↦ Subtype.ext (hHb x))
  · exact H.aH0 a (fun _ hx ↦ hs.1 (Or.inl hx))
      (fun _ hx ↦ ht.1 (Or.inl hx)) (fun x ↦ Subtype.ext (hHa x))
end PoincareMT.aY.dO.Annuli.e5p
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
  {e : ι → Qa X V3} {S K : Set X}
theorem oG.isConnected (s : oG e S) : IsConnected S := by
  have hdim : 1 < Module.finrank ℝ V3 := by simp
  have hrank : 1 < Module.rank ℝ V3 := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  have hunit := isConnected_sphere hrank (0 : V3) zero_le_one
  exact isConnected_iff_connectedSpace.mpr
    (s.parametrization.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp hunit))
theorem oG.aXh [T2Space X] [PreconnectedSpace X]
    (s : oG e (frontier K)) (hK : Qm K) : IsConnected K :=
  hK.isClosed.acay s.isConnected
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.simplyConnectedSpace
    {X ι : Type*} [Qd X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) : Qf S := by
  let c : V3 ≃L[ℝ] Qc ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := PoincareMT.Proofs.M02.Topology.b8J c
  let : Qf (sphere (0 : Qc ℝ (Fin 3)) 1) :=
    PoincareMT.Proofs.M02.c2N (by simp)
  exact (s.parametrization.symm.trans H).toHomotopyEquiv.simplyConnectedSpace
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
theorem acCk
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {S : Set E}
    (hSK : S ⊆ K.space) {f : E → F} (hf : fF f S) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S := by
  classical
  obtain ⟨J, hJ, hJS, hfJ⟩ := hf
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces ↦
    t.val.cLO (J.indep t.property)
  let ccW := Finset.univ.biUnion H
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.bNi hK hN ccW
  obtain ⟨g, hg, hgv⟩ := R.cMj f
  refine ⟨g, ⟨R, hR, hRK.aaN, hg⟩, ?_⟩
  intro x hx
  have hxR : x ∈ R.space := hRK.aaN.symm ▸ hSK hx
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hJS.symm ▸ hx)
  let i : J.faces := ⟨t, ht⟩
  have hHi : ∀ A ∈ H i, R.aTV A := fun A hA ↦
    hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
  have hxH : ∀ A ∈ H i, A x ≤ 0 := by
    change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
    rw [← hH i]
    exact hxt
  obtain ⟨s, hs, hxs, hsH⟩ := R.eD8 (H i) hHi hxR hxH
  have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
    intro v hv
    rw [hH i]
    exact hsH v hv
  have am4 : (s : Set E) ⊆ R.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  obtain ⟨a, ha⟩ := hg s hs
  obtain ⟨b, hb⟩ := hfJ t ht
  have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
    intro v hv
    exact (ha (subset_convexHull ℝ _ hv)).symm.trans
      ((hgv (am4 hv)).trans (hb (hst hv)))
  have ajL : x ∈ convexHull ℝ (t : Set E) :=
    convexHull_min hst (convex_convexHull ℝ _) hxs
  exact (ha hxs).trans
    ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans
      (hb ajL).symm)
end Geometry.SimplicialComplex
namespace Set
variable {M E F : Type*} [Qb M] [Qe ℝ M]
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qe ℝ F]
theorem c8.acCl
    {s b d : Set E} (hs : c8 M s b) (hdb : d ⊆ b)
    {f : E → F} (hf : fF f d) :
    ∃ g : E → F, fF g s ∧ EqOn g f d := by
  have htri := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := htri
  obtain ⟨g, hg, hgf⟩ := K.acCk hK
    ((hdb.trans hs.1).trans hKs.symm.subset) hf
  exact ⟨g, hKs ▸ hg, hgf⟩
end Set
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}
noncomputable def n9.nbX (hf : K.n9 f)
    (hinj : InjOn f K.space) (n : ℕ) :
    K.acf n ≃ (hf.afc hinj).acf n := by
  classical
  let : Qh F := Classical.decEq _
  have kmz (s : Finset E) (hs : s ∈ K.faces) : InjOn f (s : Set E) :=
    hinj.mono ((subset_convexHull ℝ _).trans (K.convexHull_subset_space hs))
  let g : K.acf n → (hf.afc hinj).acf n := fun s =>
    ⟨s.val.image f, (hf.aq0 hinj) ▸ mem_image_of_mem _ s.property.1,
      (Finset.card_image_of_injOn (kmz s.val s.property.1)).trans s.property.2⟩
  apply Equiv.ofBijective g
  constructor
  · intro s t h
    have himage : s.val.image f = t.val.image f := congrArg Subtype.val h
    apply Subtype.ext
    apply Finset.ext
    intro x
    constructor
    · intro hx
      have hy : f x ∈ t.val.image f := himage ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hy
      have hxy : y = x := hinj
        (K.convexHull_subset_space t.property.1 (subset_convexHull ℝ _ hy))
        (K.convexHull_subset_space s.property.1 (subset_convexHull ℝ _ hx)) heq
      exact hxy ▸ hy
    · intro hx
      have hy : f x ∈ s.val.image f := himage.symm ▸ Finset.mem_image_of_mem f hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hy
      have hxy : y = x := hinj
        (K.convexHull_subset_space s.property.1 (subset_convexHull ℝ _ hy))
        (K.convexHull_subset_space t.property.1 (subset_convexHull ℝ _ hx)) heq
      exact hxy ▸ hy
  · rintro ⟨t, ht, htcard⟩
    rw [hf.aq0 hinj] at ht
    obtain ⟨s, hs, heq⟩ := ht
    have hcard : s.card = n :=
      (Finset.card_image_of_injOn (kmz s hs)).symm.trans
        ((congrArg Finset.card heq).trans htcard)
    exact ⟨⟨s, hs, hcard⟩, Subtype.ext heq⟩
theorem n9.f9E (hf : K.n9 f)
    (hinj : InjOn f K.space) :
    (hf.afc hinj).aiu = K.aiu := by
  unfold aiu
  rw [← Nat.card_congr (hf.nbX hinj 1),
    ← Nat.card_congr (hf.nbX hinj 2),
    ← Nat.card_congr (hf.nbX hinj 3)]
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
abbrev m0m := {j : Fin 3 // j ≠ 0} → ℝ
noncomputable def gV9 {S : Set V3} (hS : bh0 S) :
    amA.bBp m0m S S := by
  classical
  let A : S → Qa V3 V3 := fun x =>
    (hS.flatten x.val x.property).choose
  have hA (x : S) : (x : V3) ∈ (A x).source ∧
      ∀ y ∈ (A x).source, y ∈ S ↔ A x y 0 = 0 :=
    (hS.flatten x.val x.property).choose_spec
  let J : V3 ≃ₜ m0m × ℝ :=
    (Homeomorph.piSplitAt (0 : Fin 3) (fun _ : Fin 3 => ℝ)).trans
      (Homeomorph.prodComm ℝ m0m)
  exact
    { chart := fun i => (A i).transHomeomorph J
      pair := fun i y hy => (hA i).2 y hy
      indexAt := id
      mem_source_at := fun x => (hA x).1 }
theorem dHU {S : Set V3} (hS : bh0 S) :
    Qf S ∧ LocallyPathConnectedSpace S := by
  let c : V3 ≃L[ℝ] Qc ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := hS.parametrization.symm.trans
    (PoincareMT.Proofs.M02.Topology.b8J c)
  let : Qf (sphere (0 : Qc ℝ (Fin 3)) 1) :=
    PoincareMT.Proofs.M02.c2N (by simp)
  let : LocallyPathConnectedSpace (sphere (0 : Qc ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (H := Qc ℝ (Fin 2))
      (M := sphere (0 : Qc ℝ (Fin 3)) 1)
  exact ⟨H.toHomotopyEquiv.simplyConnectedSpace,
    H.isOpenEmbedding.locallyPathConnectedSpace⟩
theorem kcI {S : Set V3} (hS : bh0 S) :
    ∃ a : S → S → SignTypeˣ,
      (∀ i, ContinuousOn (a i) (hS.gV9.baseSet i)) ∧
      ∀ i j x, x ∈ hS.gV9.baseSet i ∩ hS.gV9.baseSet j →
        a j x = hS.gV9.dtc i j x * a i x := by
  let : Qf S := hS.dHU.1
  let : LocallyPathConnectedSpace S := hS.dHU.2
  obtain ⟨x0, hx0⟩ :=
    (show (sphere (0 : V3) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  let : Nonempty S := ⟨hS.parametrization ⟨x0, hx0⟩⟩
  exact hS.gV9.kcI
end PoincareMT.aY.bh0
end
section
open Set Geometry
namespace PoincareMT.aY.afP
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
private theorem rif
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {f : E → E}
    (pieces : {s : Finset E // s ∈ K.faces ∧ s.card = Module.finrank ℝ E + 1} → E ≃ᵃ[ℝ] E)
    (aiE : ∀ s, EqOn (pieces s) f (convexHull ℝ (s.val : Set E)))
    {V : Set E} (hV : IsOpen V) (hne : V.Nonempty) (hVK : V ⊆ K.space)
    (a : E ≃ᵃ[ℝ] E) (ha : EqOn a f V) : ∃ s, a = pieces s := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, hcard, hxs⟩ := K.dZM hK
    (hV.subset_interior_iff.mpr hVK hx)
  have hint : (interior (convexHull ℝ (s : Set E))).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    simpa using ((K.indep hs).bY5 hcard).tot
  have an3 : x ∈ closure (interior (convexHull ℝ (s : Set E))) := by
    rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure hxs
  obtain ⟨y, hyV, aB5⟩ := mem_closure_iff.mp an3 V hV hx
  have hW : IsOpen (V ∩ interior (convexHull ℝ (s : Set E))) := hV.inter isOpen_interior
  have bxy : (V ∩ interior (convexHull ℝ (s : Set E))).Nonempty := ⟨y, hyV, aB5⟩
  refine ⟨⟨s, hs, hcard⟩, AffineEquiv.toAffineMap_injective ?_⟩
  apply AffineMap.ext_on (hW.affineSpan_eq_top bxy)
  intro z hz
  exact (ha hz.1).trans ((aiE ⟨s, hs, hcard⟩) (interior_subset hz.2)).symm
theorem rig
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : 0 < Module.finrank ℝ E)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    {f : E → E} (hf : K.n9 f) (hinj : InjOn f K.space)
    {V W : Set E} (hV : IsOpen V) (hVne : V.Nonempty) (hVK : V ⊆ K.space)
    (hW : IsOpen W) (bxy : W.Nonempty) (hWK : W ⊆ K.space)
    (a b : E ≃ᵃ[ℝ] E) (ha : EqOn a f V) (hb : EqOn b f W) :
    0 < LinearMap.det (a.linear : E →ₗ[ℝ] E) *
      LinearMap.det (b.linear : E →ₗ[ℝ] E) := by
  obtain ⟨pieces, aiE, hsign⟩ :=
    abFR K hK hdim hcv hne hf hinj
  obtain ⟨s, rfl⟩ := rif K hK pieces aiE hV hVne hVK a ha
  obtain ⟨t, rfl⟩ := rif K hK pieces aiE hW bxy hWK b hb
  exact hsign s t
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem iOk
    {X ι : Type*} [Qd X]
    (c : ι → Qa X V3)
    (e f : Qa X V3)
    (hcover : ∀ x ∈ e.source ∩ f.source, ∃ i, x ∈ (c i).source)
    (hce : ∀ i, (c i).symm.trans e ∈ jz V3)
    (hcf : ∀ i, (c i).symm.trans f ∈ jz V3) :
    e.symm.trans f ∈ jz V3 := by
  apply (amL _).mpr
  apply k7.locality
  intro x hx
  obtain ⟨i, hi⟩ := hcover (e.symm x) ⟨e.map_target hx.1, hx.2⟩
  let U := (e.symm.trans (c i)).source
  have hxU : x ∈ U := ⟨hx.1, hi⟩
  have hei : e.symm.trans (c i) ∈ jz V3 := by
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz V3).symm (hce i)
  have hcomp := ((amL _).mp (hcf i)).comp
    ((amL _).mp hei)
  refine ⟨U, hxU, ?_⟩
  have hsub : (e.symm.trans f).source ∩ U ⊆
      (e.symm.trans (c i)).source ∩
        (e.symm.trans (c i)) ⁻¹' ((c i).symm.trans f).source := by
    intro y hy
    refine ⟨hy.2, (c i).map_source hy.2.2, ?_⟩
    change (c i).symm (c i (e.symm y)) ∈ f.source
    have hyi : e.symm y ∈ (c i).source := hy.2.2
    rw [(c i).left_inv hyi]
    exact hy.1.2
  apply (hcomp.mono ((e.symm.trans f).open_source.inter
    (e.symm.trans (c i)).open_source) hsub).congr
  intro y hy
  change f ((c i).symm (c i (e.symm y))) = f (e.symm y)
  have hyi : e.symm y ∈ (c i).source := hy.2.2
  rw [(c i).left_inv hyi]
theorem abKb
    {X ι : Type*} [Qd X]
    (d : ι → Qa X V3) {R A B : Set X}
    (hd : j3 d R) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (fq : frontier R ⊆ B)
    (f : X → V3) (hf : IsLocalHomeomorphOn f A)
    (hPL : ∀ i, k7 (f ∘ (d i).symm)
      ((d i).target ∩ (d i).symm ⁻¹' (A ∩ B))) :
    ∃ charts : Set (Qa X V3),
      j3 (fun c : charts => (c : Qa X V3)) R ∧
      (∀ e : Qa X V3,
        e.source ⊆ A → EqOn e f e.source → e ∈ charts) ∧
      (∀ i, (d i).restr B ∈ charts) ∧
      ∀ (e : charts) i,
        ((d i).restr B).symm.trans (e : Qa X V3) ∈
          jz V3 := by
  classical
  let original : Set (Qa X V3) :=
    {e | e.source ⊆ A ∧ EqOn e f e.source}
  let charts := original ∪ range (fun i => (d i).restr B)
  have mD (e : Qa X V3) (he : e ∈ charts) (i : ι) :
      ((d i).restr B).symm.trans e ∈ jz V3 := by
    rcases he with he | ⟨j, rfl⟩
    · apply (amL _).mpr
      have hsub : (((d i).restr B).symm.trans e).source ⊆
          (d i).target ∩ (d i).symm ⁻¹' (A ∩ B) := by
        intro x hx
        exact ⟨hx.1.1, he.1 hx.2, interior_subset hx.1.2⟩
      apply ((hPL i).mono (((d i).restr B).symm.trans e).open_source hsub).congr
      intro x hx
      exact (he.2 hx.2).symm
    · exact (d i).m5o
        (d j) (hd.compatible i j) B B
  have lV (e g : Qa X V3)
      (he : e ∈ charts) (hg : g ∈ charts) :
      e.symm.trans g ∈ jz V3 := by
    rcases he with he | ⟨i, rfl⟩
    · rcases hg with hg | ⟨j, rfl⟩
      · apply (amL _).mpr
        apply (adV (ContinuousAffineMap.id ℝ V3)
          (e.symm.trans g).open_source).congr
        intro x hx
        change x = g (e.symm x)
        have hxg : e.symm x ∈ g.source := hx.2
        have hxe : e.symm x ∈ e.source := e.map_target hx.1
        rw [hg.2 hxg, ← he.2 hxe]
        exact (e.right_inv hx.1).symm
      · have hp := (jz V3).symm (mD e (Or.inl he) j)
        simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm] using hp
    · exact mD g hg i
  refine ⟨charts, ⟨?_, fun e g => lV e g e.property g.property, hd.closed, ?_⟩,
    fun e hsource heq => Or.inl ⟨hsource, heq⟩,
    fun i => Or.inr ⟨i, rfl⟩, fun e i => mD e e.property i⟩
  · intro x
    have hx : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · obtain ⟨e, hxe, he⟩ := hf x hx
      let c := e.restr A
      have hcs : c.source ⊆ A := fun _ hy => interior_subset hy.2
      have hce : EqOn c f c.source := by
        intro y _
        exact congrFun he.symm y
      refine ⟨⟨c, Or.inl ⟨hcs, hce⟩⟩, ?_⟩
      rw [OpenPartialHomeomorph.restr_source' _ _ hA]
      exact ⟨hxe, hx⟩
    · obtain ⟨i, hi⟩ := hd.cover x
      refine ⟨⟨(d i).restr B, Or.inr ⟨i, rfl⟩⟩, ?_⟩
      rw [OpenPartialHomeomorph.restr_source' _ _ hB]
      exact ⟨hi, hx⟩
  · intro x hx
    obtain ⟨ell, v, H, hv, hxH, hzero, hH, kF⟩ := hd.halfspace x hx
    refine ⟨ell, v, H.restr B, hv, ?_, hzero, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hB]
      exact ⟨hxH, fq hx⟩
    · intro e
      apply iOk (fun i => (d i).restr B)
      · intro y hy
        obtain ⟨i, hi⟩ := hd.cover y
        refine ⟨i, ?_⟩
        rw [OpenPartialHomeomorph.restr_source' _ _ hB]
        exact ⟨hi, interior_subset hy.2.2⟩
      · exact fun i => mD e e.property i
      · exact fun i => (d i).m5o
          H (hH i) B B
    · intro y hy
      exact kF y hy.1
end PoincareMT.aY
end
section
universe u v w z
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X : Type u} {Y : Type v} [Qd X] [Qd Y]
  {ι : Type w} {κ : Type z} {R : Set X} {T : Set Y}
structure aIT (e : ι → Qa X V3)
    (d : κ → Qa Y V3) (f : C(R, T)) (U : Set R) : Prop where
  bh2 : j3 e R
  ciT : j3 d T
  acq : IsOpen U
  coordinates : ∀ x : R, x ∈ U →
    ∃ (i : ι) (j : κ) (K : SimplicialComplex ℝ V3) (V : Set R) (F : V3 → V3),
      K.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      MapsTo (Subtype.val : R → X) V (e i).source ∧
      ((e i) ∘ (Subtype.val : R → X)) '' V ⊆ K.space ∧
      K.space ⊆ (e i).target ∧
      MapsTo (e i).symm K.space ((Subtype.val : R → X) '' U) ∧
      fF F K.space ∧
      ∀ y : R, (y : X) ∈ (e i).source → e i y ∈ K.space →
        (f y : Y) ∈ (d j).source ∧ F (e i y) = d j (f y)
def aa8 (e : ι → Qa X V3)
    (d : κ → Qa Y V3) (f : C(R, T)) : Prop :=
  aIT e d f univ
def bbz (e : ι → Qa X V3)
    (d : κ → Qa Y V3) (h : R ≃ₜ T) : Prop :=
  aa8 e d ⟨h, h.continuous⟩ ∧
    aa8 d e ⟨h.symm, h.symm.continuous⟩
end PoincareMT.aY
end
section
universe u v
open Set
namespace PoincareMT.aY
variable {X : Type u} [Qd X] {ι : Type v}
def alo (e : ι → Qa X (Fin 3 → ℝ))
    (R : Set X) : Prop :=
  j3 e R ∧
    ∀ S : Set X, S ⊆ interior R → Nonempty (oG e S) →
      ∃ D : Set X, D ⊆ R ∧ Nonempty (adW e D S)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {X : Type*} [Qd X] {U : Set X} [Nonempty U]
  {ι : Type*}
local notation "V3" => (Fin 3 → ℝ)
theorem oG.abJF
    (hU : IsOpen U) {e : ι → Qa U V3} {S : Set U}
    (s : oG e S) :
    let j : Qa U X :=
      hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
    ∃ t : oG (fun i => j.symm.trans (e i)) ((Subtype.val : U → X) '' S),
      t.map = (Subtype.val : U → X) ∘ s.map ∧
      ∀ x : sphere (0 : V3) 1,
        (t.parametrization x : X) = ((s.parametrization x : U) : X) := by
  classical
  let j : Qa U X :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  have hjs : j.source = univ := rfl
  have hj (x : U) : x ∈ j.source := by rw [hjs]; exact mem_univ x
  let jS : S ≃ₜ ((Subtype.val : U → X) '' S) :=
    j.homeomorphOfImageSubsetSource (by rw [hjs]; exact subset_univ _) rfl
  have am5 : e5 (fun i => j.symm.trans (e i))
      ((Subtype.val : U → X) ∘ s.map) (sphere (0 : V3) 1) := by
    refine ⟨continuous_subtype_val.comp_continuousOn s.afd.continuousOn, ?_⟩
    intro x
    obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hm, hPL⟩ :=
      s.afd.coordinates x
    refine ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, ?_, ?_⟩
    · intro y hy
      refine ⟨j.map_source (hj (s.map y)), ?_⟩
      change j.symm (j (s.map y)) ∈ (e i).source
      rw [j.left_inv (hj (s.map y))]
      exact hm hy
    · apply hPL.congr
      intro y _
      change e i (s.map y) = e i (j.symm (j (s.map y)))
      rw [j.left_inv (hj (s.map y))]
  let t : oG (fun i => j.symm.trans (e i))
      ((Subtype.val : U → X) '' S) :=
    { parametrization := s.parametrization.trans jS
      map := (Subtype.val : U → X) ∘ s.map
      map_eq := by
        intro x
        change (s.map x : X) = ((s.parametrization x : U) : X)
        rw [s.map_eq x]
      afd := am5 }
  exact ⟨t, rfl, fun _ => rfl⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem gQm (g₀ : k5) {r : ℝ} (hr : 0 < r)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r) :
    Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5) := by
  have hclosed : closure (g₀.metric.ball 0 (g₀.s9.radius + 4)) ⊆
      {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal (g₀.s9.radius + 4)} := by
    apply closure_minimal ?_ (qIa _ _)
    exact fun x hx => (show g₀.metric.edist 0 x <
      ENNReal.ofReal (g₀.s9.radius + 4) from hx).le
  rw [hball, closure_ball _ hr.ne'] at hclosed
  intro x hx
  exact (hclosed hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
    linarith [g₀.s9.radius_pos])).mpr (by linarith))
theorem ka9 {r : ℝ} (hr : 0 < r) {U : Set cZ}
    (hU : IsOpen U) (hsub : Metric.closedBall 0 r ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ c < r ∧ Metric.ball 0 (r + c) ⊆ U := by
  have hcompact := isCompact_closedBall (0 : cZ) r
  obtain ⟨d, hd, hthick⟩ := hcompact.exists_thickening_subset_open hU hsub
  rw [thickening_closedBall hd hr.le] at hthick
  obtain ⟨c, hc, faE⟩ := exists_between (lt_min hd hr)
  refine ⟨c, hc, faE.trans_le (min_le_right d r), ?_⟩
  exact Set.Subset.trans
    (Metric.ball_subset_ball (by linarith [faE.trans_le (min_le_left d r)])) hthick
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
noncomputable def iLy (r c : ℝ) (hc : 0 < c) (hcr : c < r)
    (hdom : Metric.ball (0 : cZ) (r + c) ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5)) :
    ahm (F.slice T) := by
  let X := bni r c hc hcr
  let R := (F.event T hT).ah7 i
  let e := (F.event T hT).atJ i
  let f : cZ → (F.slice T).carrier := fun x => e (R.at6 (X x))
  let g : (F.slice T).carrier → cZ :=
    fun y => X.symm (R.ddi (gP7 F T hT i y))
  have hX : Set.MapsTo X (Metric.ball 0 2)
      (F.n5.metric.ball 0 (F.n5.s9.radius + 5)) := by
    intro x hx
    apply hdom
    rw [← gPU hc hcr]
    exact Set.mem_image_of_mem X hx
  have hf : Qp (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    ((F.event T hT).bJh i).comp_contMDiffOn
      (R.c2I.comp X.contMDiff.contMDiffOn hX)
  have hleft : Set.LeftInvOn g f (Metric.ball 0 2) := by
    intro x hx
    change X.symm (R.ddi (gP7 F T hT i (e (R.at6 (X x))))) = x
    rw [qHy F T hT i, R.dqo (hX hx), X.symm_apply_apply]
  have hlocal : f '' Metric.ball 0 2 ⊆ Set.range e := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨R.at6 (X x), rfl⟩
  have himage : Set.MapsTo (gP7 F T hT i) (f '' Metric.ball 0 2)
      (R.at6 '' F.n5.metric.ball 0
        (F.n5.s9.radius + 5)) := by
    rintro _ ⟨x, hx, rfl⟩
    change gP7 F T hT i (e (R.at6 (X x))) ∈ _
    rw [qHy F T hT i]
    exact Set.mem_image_of_mem R.at6 (hX hx)
  have hg : Qp (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    X.symm.contMDiff.comp_contMDiffOn (R.cHO.comp
      ((aacz F T hT i).mono hlocal) himage)
  exact {
    map := f
    inverse := g
    agA := hf
    yF := hg
    tA := hleft
    z7 := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg f (hleft hx)
    open_embedding := dW2 Metric.isOpen_ball hf hg hleft }
theorem qJo (r c : ℝ) (hc : 0 < c) (hcr : c < r)
    (hdom : Metric.ball (0 : cZ) (r + c) ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5))
    (x : cZ) :
    (iLy F T hT i r c hc hcr hdom).map x =
      (F.event T hT).atJ i (((F.event T hT).ah7 i).at6
        (bni r c hc hcr x)) := rfl
theorem aahl (r c : ℝ) (hc : 0 < c) (hcr : c < r)
    (hdom : Metric.ball (0 : cZ) (r + c) ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5))
    (hcap : (F.event T hT).atJ i ''
      (((F.event T hT).ah7 i).at6 '' Metric.closedBall 0 r) =
        ((F.event T hT).caps i).carrier) :
    (iLy F T hT i r c hc hcr hdom).closedBall =
      ((F.event T hT).caps i).carrier := by
  change ((F.event T hT).atJ i ∘ ((F.event T hT).ah7 i).at6 ∘
    bni r c hc hcr) '' Metric.closedBall 0 1 = _
  rw [Set.image_comp, Set.image_comp, kaW hc hcr]
  exact hcap
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
noncomputable def z72 (a : cZ) :
    ahm aQM.{u} := by
  let f : cZ → aQM.{u}.carrier := fun x => ULift.up (a + x)
  let g : aQM.{u}.carrier → cZ := fun y => y.down - a
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (dfF cZ).comp (contMDiff_const.add contMDiff_id)
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g :=
    (dfG cZ).sub contMDiff_const
  have hleft : Set.LeftInvOn g f (Metric.ball (0 : cZ) 2) := by
    intro x _
    exact add_sub_cancel_left a x
  exact {
    map := f
    inverse := g
    agA := hf.contMDiffOn
    yF := hg.contMDiffOn
    tA := hleft
    z7 := by
      rintro y ⟨x, hx, rfl⟩
      exact congrArg f (hleft hx)
    open_embedding := dW2 Metric.isOpen_ball
      hf.contMDiffOn hg.contMDiffOn hleft }
theorem z73
    (B : ahm aQM.{u}) :
    ∃ e : Qg (𝓡 3) (𝓡 3)
      aQM.{u}.carrier aQM.{u}.carrier ∞,
    ∃ L : cZ ≃L[ℝ] cZ,
    ∃ b : ℝ,
      (L : cZ →L[ℝ] cZ) =
        fderiv ℝ (fun x => (B.map x).down) 0 ∧
      0 < b ∧ b < 1 ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 →
        (e (B.map x)).down = (B.map 0).down + L (b • x)) ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 → L (b • x) ∈ Metric.ball 0 2) ∧
      (∀ y : aQM.{u}.carrier,
        y ∉ B.map '' Metric.closedBall 0 (3 / 2) → e y = y) := by
  let a := (B.map 0).down
  let C := z72.{u} a
  have hcenter : C.map 0 = B.map 0 := by
    apply ULift.ext
    exact add_zero a
  have hBC : B.map 0 ∈ C.map '' Metric.ball (0 : cZ) 2 :=
    ⟨0, by simp, hcenter⟩
  have hzero : C.inverse (B.map 0) = 0 := sub_self a
  obtain ⟨e, L, b, hL, hb, hb1, he, jU, hfix⟩ :=
    mzH B C hBC
  have aYO : (L : cZ →L[ℝ] cZ) =
      fderiv ℝ (fun x => (B.map x).down) 0 := by
    calc
      _ = fderiv ℝ (fun x => (B.map x).down - a) 0 := hL
      _ = fderiv ℝ (fun x => (B.map x).down) 0 := fderiv_sub_const a
  refine ⟨e, L, b, aYO, hb, hb1, ?_, ?_, hfix⟩
  · intro x hx
    have hm : (e (B.map x)).down = a + (C.inverse (B.map 0) + L (b • x)) :=
      congrArg ULift.down (he x hx)
    simpa only [hzero, zero_add] using hm
  · intro x hx
    simpa only [hzero, zero_add] using jU x hx
variable (B : ahm aQM.{u})
  (e : Qg (𝓡 3) (𝓡 3)
    aQM.{u}.carrier aQM.{u}.carrier ∞)
  (L : cZ ≃L[ℝ] cZ) (b : ℝ) (hb : 0 < b)
section z74
variable (a : cZ)
  (hinner : ∀ x : cZ, ‖x‖ ≤ 5 / 4 →
    (e (B.map x)).down = a + L (b • x))
include hb hinner
theorem z75 :
    e '' B.closedBall =
      {y : aQM.{u}.carrier | ‖L.symm (y.down - a)‖ ≤ b} := by
  apply Set.Subset.antisymm
  · rintro y ⟨q, ⟨x, hx, rfl⟩, rfl⟩
    have hxnorm : ‖x‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change ‖L.symm ((e (B.map x)).down - a)‖ ≤ b
    rw [hinner x (hxnorm.trans (by norm_num)), add_sub_cancel_left,
      L.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    nlinarith
  · intro y hy
    let x : cZ := b⁻¹ • L.symm (y.down - a)
    have hxnorm : ‖x‖ ≤ 1 := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
      calc
        b⁻¹ * ‖L.symm (y.down - a)‖ ≤ b⁻¹ * b :=
          mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hb.le)
        _ = 1 := inv_mul_cancel₀ hb.ne'
    have aj7 : L (b • x) = y.down - a := by
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul, L.apply_symm_apply]
    refine ⟨B.map x, ⟨x, ?_, rfl⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hxnorm
    · apply ULift.ext
      rw [hinner x (hxnorm.trans (by norm_num)), aj7]
      abel
theorem qE3 :
    e '' B.closedBallᶜ =
      {y : aQM.{u}.carrier | b < ‖L.symm (y.down - a)‖} := by
  rw [Set.image_compl_eq (f := fun y : aQM.{u}.carrier => e y)
      ⟨e.injective, e.surjective⟩,
    z75 B e L b hb a hinner]
  ext y
  change ¬ (‖L.symm (y.down - a)‖ ≤ b) ↔ b < ‖L.symm (y.down - a)‖
  exact not_le
end z74
variable (hinner : ∀ x : cZ, ‖x‖ ≤ 5 / 4 →
  (e (B.map x)).down = (B.map 0).down + L (b • x))
include hb hinner
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (phi : Qg (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
local notation "mq" => (Quotient.mk (cDR phi) :
  aVW → aSY phi)
def fsr : Set (aSY phi) :=
  bGS phi ⁻¹' {coC 0}
theorem qKF :
    Set.range (fun z : aZ => bUG phi (z, 0)) =
      fsr phi := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact qKG phi (z, 0)
  · intro hq
    let x := efR phi 0 q
    have hlog : a3p x = 0 :=
      mCm phi 0 q hq
    refine ⟨aAq x.val, ?_⟩
    change mq (ccN (aAq x.val, 0)) = q
    rw [← hlog, iLO]
    exact mCn phi 0 q
theorem iLP :
    bUG phi '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) =
      (fsr phi)ᶜ := by
  rw [aajm]
  ext q
  simp [fsr]
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qd M]
  [Qj (Qc ℝ (Fin 3)) M]
  [Qo (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem b6y (N : d9 g) {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.cO z ∈ N.carrier := by
  have h := (N.coordinate (z.1, ⟨z.2, hz.2⟩)).property
  rwa [N.cO_eq] at h
theorem iLe (N : d9 g) {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.dD (N.cO z) = z := by
  have h := N.dD_left (z.1, ⟨z.2, hz.2⟩)
  simpa only [N.cO_eq] using h
theorem aaij (N : d9 g) {x : M}
    (hx : x ∈ N.carrier) : N.cO (N.dD x) = x := by
  have h := congrArg Subtype.val (N.dD_right x hx)
  simpa only [N.cO_eq] using h
theorem kbl (N : d9 g) :
    (Set.univ : Set aZ) ×ˢ Set.Ioo (-1 : ℝ) 1 ⊆
      Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  have oT : 1 < N.epsilon⁻¹ := (one_lt_inv₀ N.epsilon_pos).mpr (by
    linarith [N.aiJ])
  intro z hz
  exact ⟨Set.mem_univ _, (neg_lt_neg oT).trans hz.2.1, hz.2.2.trans oT⟩
theorem aahe (N : d9 g)
    {U : Set e8} (hU : IsOpen U)
    (hsub : U ⊆ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    IsOpen (N.cO '' U) := by
  let lift : axX N.epsilon → e8 := fun z => (z.1, z.2.1)
  have hlift : Qi lift :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hmap : IsOpenMap (fun z : axX N.epsilon => (N.coordinate z).1) :=
    N.rO.isOpenMap_subtype_val.comp N.coordinate.isOpenMap
  have heq : N.cO '' U =
      (fun z : axX N.epsilon => (N.coordinate z).1) '' (lift ⁻¹' U) := by
    apply Set.Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      exact ⟨(z.1, ⟨z.2, (hsub hz).2⟩), hz, N.cO_eq _⟩
    · rintro x ⟨z, hz, rfl⟩
      exact ⟨lift z, hz, (N.cO_eq z).symm⟩
  rw [heq]
  exact hmap _ (hU.preimage hlift)
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem aaep :
    ∃ f : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      StrictMono f ∧ (∀ t, f (-t) = -f t) ∧ f 1 = 1 ∧
      ∀ s : ℝ, |s| ≤ 1 / 16 → f (1 - s / 2) = (1 + s)⁻¹ := by
  let l := efD (1 / 2) (by norm_num) (by norm_num)
  let u : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ := {
    toFun t := 1 - l.symm (1 - t)
    invFun t := 1 - l (1 - t)
    left_inv t := by simp
    right_inv t := by simp
    contMDiff_toFun := (contDiff_const.sub
      ((iKr (by norm_num : 0 < (1 : ℝ) / 2)
        (by norm_num)).comp (contDiff_const.sub contDiff_id))).contMDiff
    contMDiff_invFun := (contDiff_const.sub
      ((fr1 (1 / 2)).comp (contDiff_const.sub contDiff_id))).contMDiff }
  have hu (t : ℝ) : u t = 1 - l.symm (1 - t) := rfl
  have cYj : StrictMono u := by
    intro x y hxy
    exact sub_lt_sub_left (l.symm.strictMono (sub_lt_sub_left hxy 1)) 1
  have eRZ (t : ℝ) (ht : t ≤ 3 / 4) : u t = t := by
    have hl : l (1 - t) = 1 - t := eAY (1 / 2) (by
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      linarith)
    rw [hu, ← hl, l.symm_apply_apply]
    ring
  have hu0 : u 0 = 0 := eRZ 0 (by norm_num)
  have hu1 : u 1 = 1 := by
    rw [hu, sub_self]
    have hl0 : l 0 = 0 := j98 _ _ _
    rw [← hl0, l.symm_apply_apply]
    ring
  let v : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ := {
    toFun t := -u (-t)
    invFun t := -u.symm (-t)
    left_inv t := by simp
    right_inv t := by simp
    contMDiff_toFun := (u.contMDiff.comp (contMDiff_neg 𝓘(ℝ, ℝ) ∞)).neg
    contMDiff_invFun := (u.symm.contMDiff.comp (contMDiff_neg 𝓘(ℝ, ℝ) ∞)).neg }
  have hvmono : StrictMono v := by
    intro x y hxy
    exact neg_lt_neg (cYj (neg_lt_neg hxy))
  let f := v.trans u
  have dfP (t : ℝ) (ht : 0 ≤ t) : f t = u t := by
    change u (-u (-t)) = u t
    rw [eRZ (-t) (by linarith), neg_neg]
  have c2O (t : ℝ) (ht : t ≤ 0) : f t = -u (-t) := by
    change u (-u (-t)) = -u (-t)
    apply eRZ
    have hnonneg : 0 ≤ u (-t) := by
      rw [← hu0]
      exact cYj.monotone (by linarith)
    linarith
  refine ⟨f, cYj.comp hvmono, ?_, (dfP 1 (by norm_num)).trans hu1, ?_⟩
  · intro t
    rcases le_total 0 t with ht | ht
    · rw [c2O (-t) (by linarith), neg_neg, dfP t ht]
    · rw [dfP (-t) (by linarith), c2O t ht, neg_neg]
  · intro s hs
    have hs' := abs_le.mp hs
    have hpos : 0 < 1 + s := by linarith
    have hb : |s / (1 + s)| ≤ 1 / 8 := by
      rw [abs_le]
      constructor
      · apply (le_div_iff₀ hpos).mpr
        linarith
      · apply (div_le_iff₀ hpos).mpr
        linarith
    have he : l (s / (1 + s)) = s / 2 := by
      rw [qG3, gPD (1 / 2) hb]
      field_simp
      ring
    rw [dfP _ (by linarith), hu]
    have hsub : 1 - (1 - s / 2) = s / 2 := by ring
    rw [hsub, ← he, l.symm_apply_apply]
    field_simp
    ring
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def aafF
    {A B : l5.{u}} [IsEmpty B.carrier] {n : ℕ}
    (D : Fin n → l5.{u})
    (bhY : ∀ i, Qm (Set.univ : Set (D i).carrier))
    (efH : ∀ i, IsConnected (Set.univ : Set (D i).carrier))
    (efI : ∀ i,
      Nonempty (aYj (D i)) ∨ Nonempty (a4J (D i)))
    (S : aAG D A) : a8b A B := by
  classical
  let kind : Fin n → iGH := fun i =>
    if Nonempty (aYj (D i)) then .gNA else .f2z
  have hnon (i : Fin n) : kind i ≠ .awG := by
    dsimp only [kind]
    split <;> decide
  exact {
    a4D := n
    piece := D
    dQu := bhY
    dGD := efH
    kind := kind
    bA8 := fun _ => ∅
    awG := fun i hi => (hnon i hi).elim
    c3e := fun i hi => (hnon i hi).elim
    ede := by ext x; exact isEmptyElim x
    fqy := fun i _ _ hi _ => (hnon i hi).elim
    bundles := fun i hi => by
      by_cases hb : Nonempty (aYj (D i))
      · exact hb
      · simp [kind, hb] at hi
    fqz := fun i hi => by
      have hb : ¬ Nonempty (aYj (D i)) := by
        intro hb
        simp [kind, hb] at hi
      exact (efI i).resolve_left hb
    reconstruction := S }
noncomputable def aafG
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier]
    (t : Set.Ico (F.aPe T hT).kQ T) {n : ℕ}
    (D : Fin n → l5.{u})
    (bhY : ∀ i, Qm (Set.univ : Set (D i).carrier))
    (efH : ∀ i, IsConnected (Set.univ : Set (D i).carrier))
    (efI : ∀ i,
      Nonempty (aYj (D i)) ∨ Nonempty (a4J (D i)))
    (S : aAG D (F.slice t.val)) :
    iGG F T hT :=
  aadu F T hT t
    (aafF D bhY efH efI S)
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M38
noncomputable def aaae (S : l5.{u})
    {g : RiemannianMetric 3 S.carrier} {epsilon : ℝ}
    (Q : amn g epsilon) (x : S.carrier)
    (o7 : Q.carrier = connectedComponent x) :
    Qg (𝓡 3) (𝓡 3) (av7 S x).carrier Q.model.carrier ∞ := by
  let forward : Q.model.carrier → (av7 S x).carrier := fun y =>
    ⟨Q.forward y, o7.subset (Q.bPm.subset (Set.mem_range_self y))⟩
  refine {
    toEquiv := {
      toFun := fun y => Q.inverse y.1
      invFun := forward
      left_inv := ?_
      right_inv := Q.tA }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · intro y
    apply Subtype.ext
    exact Q.z7 (o7.symm.subset y.property)
  · apply contMDiffOn_univ.mp
    exact Q.yF.comp
      (contMDiff_subtype_val (U := bDL S x)).contMDiffOn
      (fun y _ => o7.symm.subset y.property)
  · apply (ContMDiff.subtypeVal_comp_iff (bDL S x) forward).mp
    exact Q.aa6
noncomputable def qGi (S : l5.{u})
    {g : RiemannianMetric 3 S.carrier} {epsilon : ℝ}
    (Q : amn g epsilon) (x : S.carrier)
    (o7 : Q.carrier = connectedComponent x) :
    a4J (av7 S x) := by
  apply kaw (av7 S x) Q.afY
    Q.aCP (aaae S Q x o7) ?_
    (eA1 S x) ?_
  · change Qm (Set.univ : Set (connectedComponent x))
    exact isCompact_univ_iff.mpr
      (isCompact_iff_compactSpace.mp (o7 ▸ Q.compact))
  · exact ⟨1, zero_lt_one, fun y u v hu hv huv =>
      Q.bPl y u v ⟨hu, hv, huv⟩⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
theorem qH3 (a : vG) :
    stereographic' 3 (-a) a = 0 := by
  change iLj (-a)
    (stereographic (norm_eq_of_mem_sphere (-a)) a) = 0
  rw [stereographic_neg_apply, map_zero]
theorem mA4 (a : vG) :
    blF (-a) 0 = a := by
  rw [← qH3 a]
  exact (stereographic' 3 (-a)).left_inv (by
    simpa only [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using
      ne_neg_of_mem_unit_sphere ℝ a)
noncomputable def bBj (p : aqG.{u}.carrier) :
    ahm aqG.{u} := by
  let f : cZ → aqG.{u}.carrier :=
    fun x => ULift.up (blF (-p.down) x)
  let g : aqG.{u}.carrier → cZ :=
    fun y => stereographic' 3 (-p.down) y.down
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f :=
    (dfF vG).comp
      (efG (-p.down)).contMDiff
  have hg : Qp (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) := by
    apply (qHX (-p.down)).comp
      (dfG vG).contMDiffOn
    rintro _ ⟨x, _, rfl⟩
    change blF (-p.down) x ≠ -p.down
    intro heq
    exact fse
      (ULift.up (-p.down) : aqG.{u}.carrier)
      (ULift.up x : aQM.{u}.carrier) (ULift.ext _ _ heq)
  have hleft : Set.LeftInvOn g f (Metric.ball (0 : cZ) 2) := by
    intro x _
    exact (stereographic' 3 (-p.down)).right_inv (by simp)
  exact {
    map := f
    inverse := g
    agA := hf.contMDiffOn
    yF := hg
    tA := hleft
    z7 := by
      rintro _ ⟨x, hx, rfl⟩
      exact congrArg f (hleft hx)
    open_embedding := dW2 Metric.isOpen_ball
      hf.contMDiffOn hg hleft }
theorem aadf (p : aqG.{u}.carrier)
    (x : cZ) :
    (bBj p).map x =
      ULift.up (blF (-p.down) x) := rfl
theorem aadg (p : aqG.{u}.carrier) :
    (bBj p).map 0 = p := by
  apply ULift.ext
  exact mA4 p.down
theorem aacL
    (B : ahm aqG.{u}) :
    ∃ e : Qg (𝓡 3) (𝓡 3)
      aqG.{u}.carrier aqG.{u}.carrier ∞,
    ∃ L : cZ ≃L[ℝ] cZ,
    ∃ b : ℝ,
      (L : cZ →L[ℝ] cZ) =
        fderiv ℝ (fun x => stereographic' 3 (-(B.map 0).down) (B.map x).down) 0 ∧
      0 < b ∧ b < 1 ∧ e (B.map 0) = B.map 0 ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 →
        e (B.map x) = ULift.up
          (blF (-(B.map 0).down) (L (b • x)))) ∧
      (∀ y : aqG.{u}.carrier,
        y ∉ B.map '' Metric.closedBall 0 (3 / 2) → e y = y) := by
  let C := bBj (B.map 0)
  have hcenter : C.map 0 = B.map 0 := aadg _
  have hBC : B.map 0 ∈ C.map '' Metric.ball (0 : cZ) 2 :=
    ⟨0, by simp, hcenter⟩
  have hzero : C.inverse (B.map 0) = 0 := qH3 _
  obtain ⟨e, L, b, hL, hb, hb1, hinner, _, hfix⟩ :=
    mzH B C hBC
  have oA (x : cZ) (hx : ‖x‖ ≤ 5 / 4) :
      e (B.map x) = ULift.up
        (blF (-(B.map 0).down) (L (b • x))) := by
    simpa only [hzero, zero_add, C, aadf] using hinner x hx
  refine ⟨e, L, b, hL, hb, hb1, ?_, oA, hfix⟩
  rw [oA 0 (by norm_num), smul_zero, map_zero,
    mA4]
  rfl
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qd M]
  [Qj (Qc ℝ (Fin 3)) M]
theorem aakf {U : Set M} (C : ae2 U) :
    IsConnected U := by
  let : ConnectedSpace aZ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  let : ConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  let : ConnectedSpace U := C.homeomorph.connectedSpace_iff.mp inferInstance
  exact isConnected_iff_connectedSpace.mpr inferInstance
theorem aakg {U : Set M} (C : ae2 U) :
    ¬ Qm U := by
  intro hU
  let : ConnectedSpace aZ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let : CompactSpace (aZ × Set.Ioo (0 : ℝ) 1) :=
    C.homeomorph.symm.compactSpace
  let : CompactSpace (Set.Ioo (0 : ℝ) 1) :=
    Function.Surjective.compactSpace
      (f := (Prod.snd : aZ × Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1))
      continuous_snd Prod.snd_surjective
  have ahM : Qm (Set.Ioo (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.mpr inferInstance
  exact (not_le_of_gt zero_lt_one) (isCompact_Ioo_iff.mp ahM)
theorem aadE
    [Qo (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (x : M)
    (hx : Qm (connectedComponent x)) :
    IsEmpty (auu g (connectedComponent x)) := by
  refine ⟨fun T => ?_⟩
  have hmem : x ∈ T.carrier := T.aCA mem_connectedComponent
  have heq : T.carrier = connectedComponent x :=
    Set.Subset.antisymm ((aakf T.cylinder).subset_connectedComponent hmem)
      T.aCA
  exact aakg T.cylinder (heq.symm ▸ hx)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (A : aZ → ℝ) (hA : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ A)
include hA
theorem aaic (hpos : ∀ z : aZ, 0 < A z) :
    ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ ∀ z : aZ, k < A z := by
  obtain ⟨m, hm, hmin⟩ := isCompact_univ.exists_forall_le'
    hA.continuous.continuousOn (fun z (_ : z ∈ Set.univ) => hpos z)
  let k : ℝ := min (1 / 4) (m / 2)
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  refine ⟨k, hk, (min_le_left _ _).trans (by norm_num), ?_⟩
  intro z
  have hkm : k ≤ m / 2 := min_le_right _ _
  have hmz : m ≤ A z := hmin z (Set.mem_univ _)
  linarith
variable (k : ℝ) (hk : 0 < k) (hk2 : k ≤ 1 / 2)
  (hAk : ∀ z : aZ, k < A z)
include hk hk2 hAk
theorem aaid :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧
      ∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        A z * aFY (1 + s) ≤ 5 / 32 ∧
        k * aFY (1 + s) ≤ 1 / 8 := by
  obtain ⟨M, hM, hbound⟩ := (isCompact_range hA.continuous).isBounded.exists_pos_norm_le
  have hAM (z : aZ) : A z ≤ M :=
    (le_abs_self (A z)).trans (by
      simpa only [Real.norm_eq_abs] using hbound (A z) ⟨z, rfl⟩)
  let ε : ℝ := min (5 / (32 * M)) (1 / (8 * k))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hP : Qi (fun s : ℝ => aFY (1 + s)) :=
    kap.continuous.comp (continuous_const.add continuous_id)
  have hn : {s : ℝ | aFY (1 + s) < ε} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt hP continuous_const).mem_nhds (by
      simpa only [Set.mem_setOf_eq, add_zero, mA2] using hε)
  obtain ⟨δ, hδ, bxD⟩ := Metric.mem_nhds_iff.mp hn
  let η : ℝ := min δ (1 / 8)
  refine ⟨η, lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro z s hs hsη
  have hsδ : s < δ := hsη.trans_le (min_le_left _ _)
  have hPs : aFY (1 + s) < ε := bxD (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs] using hsδ)
  have hP0 : 0 < aFY (1 + s) :=
    (fsh _).mpr (by linarith)
  have hPM := (lt_div_iff₀ (by positivity : 0 < 32 * M)).mp
    (hPs.trans_le (min_le_left _ _))
  have hPk := (lt_div_iff₀ (by positivity : 0 < 8 * k)).mp
    (hPs.trans_le (min_le_right _ _))
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right (hAM z) hP0.le
    nlinarith
  · nlinarith
theorem aaie :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧
      (∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        dsI A k hA hk hk2 hAk (z, s / (1 + s)) = (z, k * s)) ∧
      (∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        dsI A k hA hk hk2 hAk
          (z, 1 - A z * aFY (1 + s)) = (z, 1 - k * s)) := by
  obtain ⟨η, hη, hη8, cQ⟩ := aaid A hA k hk hk2 hAk
  refine ⟨η, hη, hη8, ?_, ?_⟩
  · intro z s hs hsη
    exact z7x A k hA hk hk2 hAk z hs (hsη.le.trans hη8)
  · intro z s hs hsη
    exact z7y A k hA hk hk2 hAk z
      (cQ z s hs hsη).1 (cQ z s hs hsη).2
omit k hk hk2 hAk in
theorem aacc (hpos : ∀ z : aZ, 0 < A z) :
    ∃ G : Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞,
    ∃ k η : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ 0 < η ∧ η ≤ 1 / 8 ∧
      G '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) = Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 ∧
      (∀ p : e8, (G p).1 = p.1) ∧
      (∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        G (z, s / (1 + s)) = (z, k * s)) ∧
      (∀ z : aZ, ∀ s : ℝ, 0 < s → s < η →
        G (z, 1 - A z * aFY (1 + s)) = (z, 1 - k * s)) := by
  obtain ⟨k, hk, hk2, hAk⟩ := aaic A hA hpos
  obtain ⟨η, hη, hη8, jG, j4⟩ :=
    aaie A hA k hk hk2 hAk
  refine ⟨dsI A k hA hk hk2 hAk, k, η, hk, hk2, hη, hη8,
    z7w A k hA hk hk2 hAk, ?_, jG, j4⟩
  intro p
  rfl
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Topology
open Topology
universe u
namespace PoincareMT
namespace aAF
noncomputable def append {m n : ℕ}
    {pieces : Fin m → l5.{u}}
    {dfB : Fin n → l5.{u}}
    {A B : l5.{u}}
    (D : aAF pieces A)
    (E : aAF dfB B)
    (hp : ∀ i, Nonempty (pieces i).carrier)
    (hq : ∀ i, Nonempty (dfB i).carrier) :
    aAF (Fin.append pieces dfB) (A.sum B) where
  region := Fin.append (fun i => Sum.inl '' D.region i) (fun i => Sum.inr '' E.region i)
  aKS := by
    intro i
    cases i using Fin.addCases with
    | left i =>
        simp only [Fin.append_left]
        exact isOpenMap_inl _ (D.aKS i)
    | right i =>
        simp only [Fin.append_right]
        exact isOpenMap_inr _ (E.aKS i)
  by2 := by
    intro i
    cases i using Fin.addCases with
    | left i =>
        simp only [Fin.append_left]
        exact IsClosedEmbedding.inl.isClosed_iff_image_isClosed.mp (D.by2 i)
    | right i =>
        simp only [Fin.append_right]
        exact IsClosedEmbedding.inr.isClosed_iff_image_isClosed.mp (E.by2 i)
  identify := by
    intro i
    cases i using Fin.addCases with
    | left i =>
        rw [Fin.append_left pieces dfB i]
        simp only [Fin.append_left]
        exact (D.identify i).sumInl B (Classical.choice (hp i))
    | right i =>
        rw [Fin.append_right pieces dfB i]
        simp only [Fin.append_right]
        exact (E.identify i).sumInr A (Classical.choice (hq i))
  pairwise_disjoint := by
    intro i j hij
    cases i using Fin.addCases with
    | left i =>
        cases j using Fin.addCases with
        | left j =>
            simp only [Fin.append_left]
            exact Set.disjoint_image_of_injective Sum.inl_injective
              (D.pairwise_disjoint i j (fun h => hij (congrArg (Fin.castAdd n) h)))
        | right j =>
            simp only [Fin.append_left, Fin.append_right]
            exact Set.disjoint_left.mpr (by
              rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
              cases h)
    | right i =>
        cases j using Fin.addCases with
        | left j =>
            simp only [Fin.append_left, Fin.append_right]
            exact Set.disjoint_left.mpr (by
              rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
              cases h)
        | right j =>
            simp only [Fin.append_right]
            exact Set.disjoint_image_of_injective Sum.inr_injective
              (E.pairwise_disjoint i j (fun h => hij (congrArg (Fin.natAdd m) h)))
  cover := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    cases x with
    | inl x =>
        have hx : x ∈ ⋃ i, D.region i := by rw [D.cover]; exact Set.mem_univ x
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        refine Set.mem_iUnion.mpr ⟨Fin.castAdd n i, ?_⟩
        simpa only [Fin.append_left] using Set.mem_image_of_mem Sum.inl hi
    | inr x =>
        have hx : x ∈ ⋃ i, E.region i := by rw [E.cover]; exact Set.mem_univ x
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        refine Set.mem_iUnion.mpr ⟨Fin.natAdd m i, ?_⟩
        simpa only [Fin.append_right] using Set.mem_image_of_mem Sum.inr hi
noncomputable def sumRight {A B X : l5.{u}}
    (D : aAF ![A, B] X)
    (Z : l5.{u}) (a : A.carrier) :
    aAF ![A, B.sum Z] (X.sum Z) where
  region := ![Sum.inl '' D.region 0, (Sum.inl '' D.region 1) ∪ Set.range Sum.inr]
  aKS := by
    intro i
    fin_cases i
    · exact isOpenMap_inl _ (D.aKS 0)
    · exact (isOpenMap_inl _ (D.aKS 1)).union isOpen_range_inr
  by2 := by
    intro i
    fin_cases i
    · exact IsClosedEmbedding.inl.isClosed_iff_image_isClosed.mp (D.by2 0)
    · exact (IsClosedEmbedding.inl.isClosed_iff_image_isClosed.mp
        (D.by2 1)).union isClosed_range_inr
  identify := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i
    · exact (D.identify 0).sumInl Z a
    · change ak4 (B.sum Z) (X.sum Z) Set.univ
        ((Sum.inl '' D.region 1) ∪ Set.range Sum.inr)
      have E : ak4 B X Set.univ (D.region 1) := D.identify 1
      have h := E.sumRight Z isOpen_univ (D.aKS 1)
      rw [Set.image_univ, Set.range_inl_union_range_inr] at h
      exact h
  pairwise_disjoint := by
    have hd : Disjoint (Sum.inl '' D.region 0 : Set (X.sum Z).carrier)
        ((Sum.inl '' D.region 1) ∪ Set.range Sum.inr) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ (hy | hy)
      · rcases hy with ⟨y, hy, heq⟩
        have heq' : y = x := Sum.inl_injective heq
        subst y
        exact Set.disjoint_left.mp (D.pairwise_disjoint 0 1 (by decide)) hx hy
      · rcases hy with ⟨y, heq⟩
        cases heq
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  cover := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    cases x with
    | inl x =>
        have hx : x ∈ ⋃ i, D.region i := by rw [D.cover]; exact Set.mem_univ x
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        fin_cases i
        · exact Set.mem_iUnion.mpr ⟨0, Set.mem_image_of_mem Sum.inl hi⟩
        · exact Set.mem_iUnion.mpr ⟨1, Or.inl (Set.mem_image_of_mem Sum.inl hi)⟩
    | inr x =>
        exact Set.mem_iUnion.mpr ⟨1, Or.inr ⟨x, rfl⟩⟩
end aAF
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace aAF
variable {n : ℕ} {pieces : Fin n → l5.{u}}
  {A : l5.{u}}
def iKb (D : aAF pieces A) (q : Fin n → Prop) :
    TopologicalSpace.Opens A.carrier :=
  ⟨⋃ i : {i // q i}, D.region i.val, isOpen_iUnion (fun i => D.aKS i.val)⟩
noncomputable def z4p (D : aAF pieces A)
    (q : Fin n → Prop) :
    c4a (fun i : {i // q i} => pieces i.val)
      (A.opens (D.iKb q)) := by
  classical
  let e := (Fintype.equivFin {i // q i}).symm
  refine ⟨Fintype.card {i // q i}, e, {
    initial := A.opens (D.iKb q)
    disjoint_union := {
      region := fun j => Subtype.val ⁻¹' D.region (e j).val
      aKS := fun j => (D.aKS _).preimage continuous_subtype_val
      by2 := fun j => (D.by2 _).preimage continuous_subtype_val
      identify := fun j => (D.identify (e j).val).qC3
        (D.iKb q) (fun _ hx => Set.mem_iUnion.mpr ⟨e j, hx⟩)
      pairwise_disjoint := ?_
      cover := ?_ }
    operations := Relation.ReflTransGen.refl }⟩
  · intro i j hij
    apply (D.pairwise_disjoint _ _ ?_).preimage Subtype.val
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
    obtain ⟨j, rfl⟩ := e.surjective i
    exact Set.mem_iUnion.mpr ⟨j, hi⟩
end aAF
namespace a8b
variable {A B : l5.{u}}
noncomputable abbrev frR (S : a8b A B) :
    l5.{u} :=
  S.reconstruction.initial.opens
    (S.reconstruction.disjoint_union.iKb (fun i => S.kind i ≠ .awG))
noncomputable def z4q (S : a8b A B) :
    c4a
      (fun i : {i : Fin S.a4D // S.kind i ≠ .awG} => S.piece i.val)
      S.frR :=
  S.reconstruction.disjoint_union.z4p (fun i => S.kind i ≠ .awG)
theorem z4r (S : a8b A B)
    (i : Fin S.a4D) (hi : S.kind i = .awG) :
    IsOpen (S.bA8 i) := by
  obtain ⟨x, hx⟩ := S.c3e i hi
  rw [hx]
  exact isOpen_connectedComponent
theorem z4s (S : a8b A B)
    (i : Fin S.a4D) (hi : S.kind i = .awG) :
    IsClosed (S.bA8 i) := by
  obtain ⟨x, hx⟩ := S.c3e i hi
  rw [hx]
  exact isClosed_connectedComponent
noncomputable def z4t (S : a8b A B) :
    aAF S.piece (B.sum S.frR) := by
  classical
  let D := S.reconstruction.disjoint_union
  let Z := S.frR
  let U := D.iKb (fun i => S.kind i ≠ .awG)
  let region : Fin S.a4D → Set (B.sum Z).carrier := fun i =>
    if S.kind i = .awG then Sum.inl '' S.bA8 i
    else Sum.inr '' (Subtype.val ⁻¹' D.region i)
  refine {
    region := region
    aKS := ?_
    by2 := ?_
    identify := ?_
    pairwise_disjoint := ?_
    cover := ?_ }
  · intro i
    dsimp [region]
    split_ifs with hi
    · exact isOpenMap_inl _ (S.z4r i hi)
    · exact isOpenMap_inr _ ((D.aKS i).preimage continuous_subtype_val)
  · intro i
    dsimp [region]
    split_ifs with hi
    · exact isClosedMap_inl _ (S.z4s i hi)
    · exact isClosedMap_inr _ ((D.by2 i).preimage continuous_subtype_val)
  · intro i
    let x := (S.dGD i).nonempty.choose
    dsimp [region]
    split_ifs with hi
    · exact (S.awG i hi).sumInl Z x
    · exact ((D.identify i).qC3 U
        (fun _ hx => Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)).sumInr B x
  · intro i j hij
    dsimp [region]
    split_ifs with hi hj
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (S.fqy i j hij hi hj)
    · exact Set.disjoint_image_inl_image_inr
    · exact Set.disjoint_image_inl_image_inr.symm
    · exact Set.disjoint_image_of_injective Sum.inr_injective
        ((D.pairwise_disjoint i j hij).preimage Subtype.val)
  · apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    cases x with
    | inl x =>
        have hx : x ∈ ⋃ i : {i // S.kind i = .awG}, S.bA8 i.val :=
          S.ede.symm ▸ Set.mem_univ x
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        apply Set.mem_iUnion.mpr
        refine ⟨i.val, ?_⟩
        simp only [region, if_pos i.property]
        exact Set.mem_image_of_mem _ hi
    | inr x =>
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
        apply Set.mem_iUnion.mpr
        refine ⟨i.val, ?_⟩
        simp only [region, if_neg i.property]
        exact Set.mem_image_of_mem _ hi
noncomputable def z4u (S : a8b A B) :
    Qg (𝓡 3) (𝓡 3) (B.sum S.frR).carrier
      S.reconstruction.initial.carrier ∞ :=
  S.z4t.diffeomorph S.reconstruction.disjoint_union
end a8b
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem z4L
    {F : kW.{u}} {T T' : ℝ}
    {hT' : T' ∈ F.lG}
    (E' : cn9 F T' hT')
    (hT : T ∈ F.lG)
    (aFM : ∀ s : ℝ, T < s → s ∈ F.lG → T' ≤ s) :
    E'.predecessor ≤ T := by
  rcases E'.fqA with hzero | hpred
  · rw [hzero]
    exact F.ao7 (F.aiI hT)
  · by_contra hnot
    have hTp : T < E'.predecessor := lt_of_not_ge hnot
    have z4M : E'.predecessor < T' :=
      E'.dGE.trans E'.gNw
    exact (not_lt_of_ge (aFM E'.predecessor hTp hpred)) z4M
theorem qC6
    {F : kW.{u}} {T T' : ℝ}
    {hT' : T' ∈ F.lG}
    (E' : cn9 F T' hT')
    (hT : T ∈ F.lG) (horder : T < T')
    (aFM : ∀ s : ℝ, T < s → s ∈ F.lG → T' ≤ s) :
    E'.predecessor = T := by
  have hle := z4L E' hT aFM
  apply le_antisymm hle
  by_contra hnot
  have hpt : E'.predecessor < T := lt_of_not_ge hnot
  by_cases j9s : T ≤ E'.blz
  · exact Set.disjoint_left.mp E'.ezp hT ⟨hpt, j9s⟩
  · exact Set.disjoint_left.mp E'.f2A hT
      ⟨lt_of_not_ge j9s, horder⟩
theorem z4N
    {F : kW.{u}} {T T' : ℝ}
    {hT' : T' ∈ F.lG}
    (E' : cn9 F T' hT')
    (iKd : E'.predecessor = T) :
    T < E'.blz := by
  simpa [iKd] using E'.dGE
theorem z4O
    {F : kW.{u}} {T T' : ℝ}
    {hT' : T' ∈ F.lG}
    (E' : cn9 F T' hT')
    (iKd : E'.predecessor = T) :
    Set.Icc T E'.blz ⊆ F.vO := by
  simpa [iKd] using E'.j44
theorem z4P
    {F : kW.{u}} {T T' : ℝ}
    {hT' : T' ∈ F.lG}
    (E' : cn9 F T' hT')
    (iKd : E'.predecessor = T) :
    Disjoint F.lG (Set.Ioc T E'.blz) := by
  simpa [iKd] using E'.ezp
theorem z4Q
    {A B : l5.{u}}
    (d : Qg (𝓡 3) (𝓡 3) A.carrier B.carrier ∞)
    (x : A.carrier) :
    Set.image d (connectedComponent x) = connectedComponent (d x) := by
  simpa [connectedComponentIn_univ] using
    d.toHomeomorph.image_connectedComponentIn (s := (Set.univ : Set A.carrier))
      (x := x) (Set.mem_univ x)
variable {M : Type u} [Qd M] [MeasurableSpace M] [BorelSpace M]
  [Qj (Qc ℝ (Fin 3)) M]
  [Qo (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
theorem z4R
    (I : bf9 N) (L : bGE I)
    (e : bpg I L)
    (i : Fin (a13 I L e).conclusion.a4D)
    (hi : (a13 I L e).conclusion.kind i = .awG) :
    e.1 < I.b2J.bWV := by
  have z4S : e.1 ≤ I.b2J.bWV :=
    f2B I L e
  apply lt_of_le_of_ne z4S
  intro heq
  have hempty : IsEmpty
      (I.global.certificate.flow.slice e.1).carrier := by
    rw [heq]
    exact I.b2J.ljV
  have hnot :
      (a13 I L e).conclusion.kind i ≠ .awG :=
    (a13 I L e).j43 hempty i
  exact (hnot hi).elim
theorem qC5
    (I : bf9 N) (L : bGE I)
    (e : bpg I L)
    (heH : e.1 < I.b2J.bWV) :
    ∃ e' : bpg I L, e.1 < e'.1 ∧
      ∀ s : ℝ, e.1 < s → s ∈ I.global.certificate.flow.lG →
        e'.1 ≤ s := by
  classical
  let F := I.global.certificate.flow
  let H := I.b2J.bWV
  have z4T : 0 ≤ H :=
    F.ao7 I.b2J.ljU
  have z4U : H ∈ (↑L.c3H : Set ℝ) := by
    rw [L.eX7]
    exact ⟨I.b2J.ljW, z4T, le_rfl⟩
  let later : Finset ℝ := L.c3H.filter (fun s => e.1 < s)
  have cZm : later.Nonempty := by
    refine ⟨H, Finset.mem_filter.mpr ⟨z4U, heH⟩⟩
  let T' : ℝ := later.min' cZm
  have qC9 : T' ∈ later := Finset.min'_mem later cZm
  have qDa : T' ∈ (↑L.c3H : Set ℝ) :=
    (Finset.mem_filter.mp qC9).1
  have z4V : T' ≤ H := by
    have h := qDa
    rw [L.eX7] at h
    exact h.2.2
  have aFM : ∀ s : ℝ, e.1 < s → s ∈ F.lG → T' ≤ s := by
    intro s hes hs
    by_cases hsH : s ≤ H
    · have z4W : 0 ≤ s :=
        F.ao7 (F.aiI hs)
      have z4X : s ∈ (↑L.c3H : Set ℝ) := by
        rw [L.eX7]
        exact ⟨hs, z4W, hsH⟩
      exact Finset.min'_le later s
        (Finset.mem_filter.mpr ⟨z4X, hes⟩)
    · exact z4V.trans (le_of_lt (lt_of_not_ge hsH))
  exact ⟨⟨T', qDa⟩, (Finset.mem_filter.mp qC9).2, aFM⟩
theorem z4F
    (I : bf9 N) (L : bGE I)
    (e : bpg I L)
    (fO : ∀ e' : bpg I L, e.1 ≤ e'.1) :
    (a13 I L e).predecessor = 0 := by
  let E := a13 I L e
  rcases E.fqA with hzero | hmem
  · exact hzero
  have aKe : 0 ≤ E.predecessor :=
    I.global.certificate.flow.ao7
      (I.global.certificate.flow.aiI hmem)
  have hlt : E.predecessor < e.1 := E.dGE.trans E.gNw
  have gEA : E.predecessor ∈ (↑L.c3H : Set ℝ) := by
    rw [L.eX7]
    exact ⟨hmem, aKe, hlt.le.trans (f2B I L e)⟩
  exact (not_lt_of_ge (fO ⟨E.predecessor, gEA⟩) hlt).elim
noncomputable def qCZ
    (I : bf9 N) (L : bGE I)
    (e : bpg I L)
    (i : Fin (a13 I L e).conclusion.a4D)
    (hi : (a13 I L e).conclusion.kind i = .awG) :
    iGD I.global.certificate.flow I.b2J.bWV
      I.iGE.event e.1 (eX8 I L e)
      (a13 I L e) i := by
  let F := I.global.certificate.flow
  let hexists := qC5 I L e
    (z4R I L e i hi)
  let e' := Classical.choose hexists
  have horder : e.1 < e'.1 := (Classical.choose_spec hexists).1
  have aFM : ∀ s : ℝ, e.1 < s → s ∈ F.lG → e'.1 ≤ s :=
    (Classical.choose_spec hexists).2
  let E' := a13 I L e'
  have hnext : E'.predecessor = e.1 :=
    qC6 E' (eX8 I L e)
      horder aFM
  have hpre : e.1 < E'.blz := z4N E' hnext
  have hdomain : Set.Icc e.1 E'.blz ⊆ F.vO :=
    z4O E' hnext
  have qDb : Disjoint F.lG (Set.Ioc e.1 E'.blz) :=
    z4P E' hnext
  let d : Qg (𝓡 3) (𝓡 3)
      (F.slice e.1).carrier (F.slice E'.blz).carrier ∞ :=
    (F.am3 e.1 E'.blz hpre hdomain qDb).identify
      ⟨E'.blz, ⟨hpre.le, le_rfl⟩⟩
  let xO := (a13 I L e).conclusion.c3e i hi
  let x := Classical.choose xO
  have hx := Classical.choose_spec xO
  refine
    { dV7 := e'.1
      target_mem := eX8 I L e'
      j45 := f2B I L e'
      successor :=
        { order := horder
          zug := f2B I L e'
          zuh := aFM
          zui := hnext
          moJ := hpre
          vO := hdomain
          gNy := qDb
          transport := d
          zuj := fun y => rfl
          qnf := d x
          zuk := ?_ } }
  rw [hx]
  exact z4Q d x
end PoincareMT
end
section
open Set Metric Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M74.efA
variable {Y : l5.{u}} (D : efA Y)
theorem myC :
    Qp (𝓡 3) (𝓡 3) ∞ D.cDC D.f4D := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  rcases D.myD x with hx₁ | hx₂ | ⟨q, rfl⟩
  · have hlocal := myE.contMDiff.contMDiffAt.comp x
      (D.bWC.contMDiffAt (D.first.open_source.mem_nhds hx₁))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [D.first.open_source.mem_nhds hx₁] with y hy
    exact D.f4E hy
  · have hne : D.second x ≠ 0 := fun h => hx ((D.qDw hx₂).mp h)
    have hlocal := (z5q hne).contMDiffAt.comp x
      (D.caB.contMDiffAt (D.second.open_source.mem_nhds hx₂))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [D.second.open_source.mem_nhds hx₂] with y hy
    exact D.f4F hy
  · have ht := D.b9.map_source (D.j9E q)
    have hlocal := qDx.contMDiffAt.comp (D.b9 (q, 0))
      (D.j9F.contMDiffAt (D.b9.open_target.mem_nhds ht))
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [D.b9.open_target.mem_nhds ht] with y hy
    have heq := D.myF (D.b9.map_target hy)
    rwa [D.b9.right_inv hy] at heq
theorem myG (q0 : aZ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (D.cLd q0) := by
  intro z
  rcases lt_trichotomy ‖z‖ 2 with hz | hz | hz
  · have hball : z ∈ ball (0 : cZ) 2 := mem_ball_zero_iff.mpr hz
    have hlocal := D.j9G.contMDiffAt.comp z
      (myH.contDiffAt (isOpen_ball.mem_nhds hball)).contMDiffAt
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hball] with w hw
    simp only [cLd, if_pos (mem_ball_zero_iff.mp hw), Function.comp_apply]
  · have hne : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
    have hp : dWZ q0 z ∈ D.b9.source := by
      simpa only [dWZ, hz, qDy]
        using D.j9E (bDK q0 z)
    have hi := (qDz q0).contMDiffAt
      (isOpen_compl_singleton.mem_nhds hne)
    have hlocal := (D.j9H.contMDiffAt
      (D.b9.open_source.mem_nhds hp)).comp z hi
    apply hlocal.congr_of_eventuallyEq
    have hsource := hi.continuousAt.eventually (D.b9.open_source.mem_nhds hp)
    filter_upwards [isOpen_compl_singleton.mem_nhds hne, hsource] with w hwn hw
    exact D.z5r q0 hwn hw
  · have hopen : IsOpen {w : cZ | 2 < ‖w‖} :=
      isOpen_lt continuous_const continuous_norm
    have hlocal := D.j9I.contMDiffAt.comp z
      (z5s hz).contMDiffAt
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [cLd, if_neg (not_lt_of_ge hw.le), if_pos hw, Function.comp_apply]
noncomputable def gPu (q0 : aZ) :
    Qa Y.carrier cZ where
  toFun := D.cDC
  invFun := D.cLd q0
  source := D.f4D
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := (D.qDA q0 z).1
  left_inv' _ hx := D.myI q0 hx
  right_inv' z _ := (D.qDA q0 z).2
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := D.myC.continuousOn
  continuousOn_invFun := (D.myG q0).continuous.continuousOn
@[simp] theorem afww (q0 : aZ) :
    (D.gPu q0).source = {D.second.symm 0}ᶜ := rfl
@[simp] theorem afwx (q0 : aZ) :
    (D.gPu q0).target = univ := rfl
@[simp] theorem afwy (q0 : aZ) (x : Y.carrier) :
    D.gPu q0 x = D.cDC x := rfl
@[simp] theorem afwz (q0 : aZ) (z : cZ) :
    (D.gPu q0).symm z = D.cLd q0 z := rfl
noncomputable def z5t (q0 : aZ) (v : aBi) :
    Qg (𝓡 3) (𝓡 3) Y.carrier aBi ∞ := by
  apply z5u Y v (D.gPu q0) (D.swap.gPu q0)
    rfl rfl
  · apply eq_univ_of_forall
    intro x
    change x ≠ D.second.symm 0 ∨ x ≠ D.first.symm 0
    by_cases hx : x = D.second.symm 0
    · exact Or.inr (fun heq => D.z5v (heq.symm.trans hx))
    · exact Or.inl hx
  · intro x hx
    change x ≠ D.first.symm 0 ↔ D.cDC x ≠ 0
    exact (not_congr (D.z5w q0 hx)).symm
  · intro x _ _
    exact D.z5x x
  · exact D.myC
  · exact D.swap.myC
  · exact D.myG q0
  · exact D.swap.myG q0
end PoincareMT.M74.efA
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
set_option linter.style.haveILetI false in
theorem aakj
    {M : Type u} [Qd M] [MeasurableSpace M] [BorelSpace M]
    [Qj (Qc ℝ (Fin 3)) M]
    [Qo (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qf M]
    {N : aPs (M := M)}
    (I : bf9 N) (C : f2y I)
    (aakl :
      ∀ {D : l5.{u}} (_B : aYj D)
        (_hc : Qm (Set.univ : Set D.carrier)),
        ¬ Qf D.carrier) :
    ∀ j : Fin C.gNv,
      (a13 I C.cil (C.cim j).1).conclusion.kind
        (C.cim j).2.1 = .f2z := by
  letI : Qf (I.global.certificate.flow.slice 0).carrier :=
    qK5 I
  intro j
  have hconn : IsConnected (Set.univ : Set (C.pieces j).carrier) := by
    rw [C.gNz j]
    exact (a13 I C.cil (C.cim j).1).conclusion.dGD
      (C.cim j).2.1
  letI : Qf (C.pieces j).carrier :=
    C.assembly.qK6 j hconn
  cases ayi : (a13 I C.cil (C.cim j).1).conclusion.kind
      (C.cim j).2.1 with
  | awG =>
      exact (C.qni j ayi).elim
  | gNA =>
      exfalso
      have hb : Nonempty (aYj (C.pieces j)) := by
        rw [C.gNz j]
        exact (a13 I C.cil (C.cim j).1).conclusion.bundles
          (C.cim j).2.1 ayi
      have hc : Qm (Set.univ : Set (C.pieces j).carrier) := by
        rw [C.gNz j]
        exact (a13 I C.cil (C.cim j).1).conclusion.dQu
          (C.cim j).2.1
      exact aakl (Classical.choice hb) hc (by infer_instance)
  | f2z => rfl
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
def aaki : Prop :=
  ∀ {M : Type u} [Qd M] [MeasurableSpace M] [BorelSpace M]
    [Qj (Qc ℝ (Fin 3)) M]
    [Qo (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qf M]
    {N : aPs (M := M)}
    (I : bf9 N) (C : f2y I),
    Nonempty (moG I C)
end PoincareMT
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qc ℝ (Fin 2)) M] [Qo (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adOi (e : D.ajr) (q : D.regions)
    (hq : q = D.biG e ∨ q = D.biH e)
    (C : Qa (Qc ℝ (Fin 2)) M)
    (hC : Qp (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qp (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    {a b : ℝ} (hab : a < b) (u7 : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (lC : (D.edge e.1 e.2).map '' Icc a b ⊆ C.target) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      (∀ i, c i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i : Fin n, ∃ (A : Qc ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
        (G : Qa ℝ ℝ) (h : ℝ → ℝ) (l r α β δ : ℝ),
        l < c i.castSucc ∧ c i.succ < r ∧ G.source = Ioo l r ∧
        G.source ⊆ (D.edge e.1 e.2).map ⁻¹' C.target ∧
        StrictMonoOn G G.source ∧ Qk ℝ ∞ G G.source ∧
        Qk ℝ ∞ G.symm G.target ∧ Qk ℝ ∞ h G.target ∧
        (∀ x ∈ G.target, A.symm (x, h x) ∈ C.source) ∧
        (∀ t ∈ G.source, A (C.symm ((D.edge e.1 e.2).map t)) = (G t, h (G t))) ∧
        (∀ t ∈ G.source, (D.edge e.1 e.2).map t = C (A.symm (G t, h (G t)))) ∧
        (∀ t ∈ Icc (c i.castSucc) (c i.succ),
          0 < (A (deriv (C.symm ∘ (D.edge e.1 e.2).map) t)).1) ∧
        G '' Icc (c i.castSucc) (c i.succ) = Icc (G (c i.castSucc)) (G (c i.succ)) ∧
        Icc (G (c i.castSucc)) (G (c i.succ)) ⊆ G.target ∧
        α < G (c i.castSucc) ∧ G (c i.succ) < β ∧ 0 < δ ∧
        ∀ x ∈ Ioo α β, ∀ z : ℝ, |z| < δ →
          A.symm (x, h x + z) ∈ C.source ∧
          (C (A.symm (x, h x + z)) ∈ acU D.centers D.radius ↔ z = 0) ∧
          (C (A.symm (x, h x + z)) ∈ connectedComponentIn
            (acU D.centers D.radius)ᶜ q ↔ 0 < z) ∧
          (0 ≤ z → C (A.symm (x, h x + z)) ∈ closure (connectedComponentIn
            (acU D.centers D.radius)ᶜ q)) := by
  obtain ⟨n, c, hn, hc, fO, hlast, ahw, aiE⟩ :=
    D.adOj e C hC aHi hab u7 lC
  refine ⟨n, c, hn, hc, fO, hlast, ahw, ?_⟩
  intro i
  obtain ⟨v, L, G, f, l, r, _, hL, hl, hr, hGs, hGC, _, hmono, hG, apS,
    hf, _, r7, himage, hIG, mo, _, hsource, _⟩ := aiE i
  have aUu (x : ℝ) (hx : x ∈ G.target) : L.symm (x, f x) ∈ C.source := by
    have hs := (hsource (mem_image_of_mem (fun t => m8.symm (t, f t)) hx)).2
    change (m8.trans L.symm) (m8.symm (x, f x)) ∈ C.source at hs
    simpa only [ContinuousLinearEquiv.trans_apply, m8.apply_symm_apply] using hs
  have hmap (t : ℝ) (ht : t ∈ G.source) :
      (D.edge e.1 e.2).map t = C (L.symm (G t, f (G t))) := by
    rw [← r7 t ht, L.symm_apply_apply, C.right_inv (hGC ht)]
  obtain ⟨A, h, α, β, δ, hfst, hh, bo3, bcg, hα, hβ, hδ, ajU⟩ :=
    D.adOl e q hq C L G f
      (hc Fin.castSucc_lt_succ).le hl hr (ahw i.castSucc).1 (ahw i.succ).2
      hGs hmono hf aUu hmap
  refine ⟨A, G, h, l, r, α, β, δ, hl, hr, hGs, hGC, hmono, hG, apS, hh,
    bo3, ?_, bcg, ?_, himage, hIG, hα, hβ, hδ, ajU⟩
  · intro t ht
    rw [bcg t ht, C.left_inv (bo3 _ (G.map_source ht)), A.apply_symm_apply]
  · intro t ht
    rw [hfst, hL]
    exact mo t ht
end afO
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology Manifold
open Poincare.Topology.Plane.Curves
namespace Poincare.Topology.Plane.Curves
theorem r37
    {E : Type*} [Qb E] [Qe ℝ E] {f : ℝ → E}
    (A : E ≃L[ℝ] (ℝ × ℝ)) (G : Qa ℝ ℝ) {h : ℝ → ℝ}
    (hG : Qk ℝ ∞ G G.source) (hh : Qk ℝ ∞ h G.target)
    (r7 : ∀ t ∈ G.source, A (f t) = (G t, h (G t)))
    {t : ℝ} (ht : t ∈ G.source) (hf : Ql ℝ f t) :
    A (deriv f t) = deriv G t • ((1 : ℝ), deriv h (G t)) := by
  have hdG := ((hG t ht).contDiffAt (G.open_source.mem_nhds ht)).differentiableAt (by simp)
  have hdh := ((hh (G t) (G.map_source ht)).contDiffAt
    (G.open_target.mem_nhds (G.map_source ht))).differentiableAt (by simp)
  have cNY := A.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  have cqI := hdG.hasDerivAt.prodMk (hdh.hasDerivAt.comp t hdG.hasDerivAt)
  have heq : (A ∘ f) =ᶠ[𝓝 t] (fun u => (G u, h (G u))) :=
    Filter.mem_of_superset (G.open_source.mem_nhds ht) (r7 ·)
  have hderiv := cNY.unique (cqI.congr_of_eventuallyEq heq)
  change A (deriv f t) = (deriv G t, deriv h (G t) * deriv G t) at hderiv
  rw [hderiv]
  ext <;> simp [smul_eq_mul, mul_comm]
end Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qc ℝ (Fin 2)) M] [Qo (𝓡 2) ∞ M]
variable (D : afO (M := M))
omit [T2Space M] in
theorem adN3 (e : D.ajr) (R : D.regions)
    (C : Qa (Qc ℝ (Fin 2)) M)
    (aHi : Qp (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (A B : Qc ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (G H : Qa ℝ ℝ) (f g : ℝ → ℝ)
    (hG : Qk ℝ ∞ G G.source) (hH : Qk ℝ ∞ H H.source)
    (hf : Qk ℝ ∞ f G.target) (hg : Qk ℝ ∞ g H.target)
    (bo3 : ∀ x ∈ G.target, A.symm (x, f x) ∈ C.source)
    (bBJ : ∀ x ∈ H.target, B.symm (x, g x) ∈ C.source)
    (r38 : ∀ t ∈ G.source, (D.edge e.1 e.2).map t = C (A.symm (G t, f (G t))))
    (adOA : ∀ t ∈ H.source, (D.edge e.1 e.2).map t = C (B.symm (H t, g (H t))))
    {t : ℝ} (htG : t ∈ G.source) (htH : t ∈ H.source)
    (adOB : 0 < (A (deriv (C.symm ∘ (D.edge e.1 e.2).map) t)).1)
    (adOC : 0 < (B (deriv (C.symm ∘ (D.edge e.1 e.2).map) t)).1)
    {α β γ η δA δB : ℝ} (htA : G t ∈ Ioo α β) (htB : H t ∈ Ioo γ η)
    (hδA : 0 < δA) (hδB : 0 < δB)
    (cwX : ∀ x ∈ Ioo α β, ∀ z : ℝ, |z| < δA →
      A.symm (x, f x + z) ∈ C.source ∧
      (C (A.symm (x, f x + z)) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ R ↔ 0 < z))
    (adOD : ∀ x ∈ Ioo γ η, ∀ z : ℝ, |z| < δB →
      B.symm (x, g x + z) ∈ C.source ∧
      (C (B.symm (x, g x + z)) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ R ↔ 0 < z)) :
    ∃ (d : Qc ℝ (Fin 2)) (ℓ : Qc ℝ (Fin 2) →L[ℝ] ℝ),
      d = A.symm (0, 1) ∧ d ≠ 0 ∧
      ℓ = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A.toContinuousLinearMap ∧
      (A d).2 - deriv f (G t) * (A d).1 = 1 ∧
      0 < (B d).2 - deriv g (H t) * (B d).1 ∧
      ℓ d = 0 ∧
      0 < ℓ (A.symm (1, deriv f (G t))) ∧
      0 < ℓ (B.symm (1, deriv g (H t))) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        C.symm ((D.edge e.1 e.2).map t) + r • d ∈ C.source ∧
        C (C.symm ((D.edge e.1 e.2).map t) + r • d) ∈ connectedComponentIn
          (acU D.centers D.radius)ᶜ R := by
  let c := C.symm ∘ (D.edge e.1 e.2).map
  let p := c t
  let v := deriv c t
  let d := A.symm ((0 : ℝ), (1 : ℝ))
  let ℓ : Qc ℝ (Fin 2) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp A.toContinuousLinearMap
  have dSd (u : ℝ) (hu : u ∈ G.source) : A (c u) = (G u, f (G u)) := by
    dsimp [c]
    rw [r38 u hu, C.left_inv (bo3 _ (G.map_source hu)), A.apply_symm_apply]
  have jxn (u : ℝ) (hu : u ∈ H.source) : B (c u) = (H u, g (H u)) := by
    dsimp [c]
    rw [adOA u hu, C.left_inv (bBJ _ (H.map_source hu)), B.apply_symm_apply]
  have bW4 : (D.edge e.1 e.2).map t ∈ C.target := by
    rw [r38 t htG]
    exact C.map_source (bo3 _ (G.map_source htG))
  have hc : Ql ℝ c t :=
    ((D.nxH e C aHi t bW4).contDiffAt
      ((C.open_target.preimage (D.c8n e).continuous).mem_nhds bW4)).differentiableAt
        (by simp)
  have hAv := r37 A G hG hf dSd htG hc
  have hBv := r37 B H hH hg jxn htH hc
  have a8C : 0 < deriv H t := by
    have he := congrArg Prod.fst hBv
    simp only [Prod.smul_mk, smul_eq_mul, mul_one] at he
    exact he ▸ adOC
  have hAp : A p = (G t, f (G t)) := dSd t htG
  have hBp : B p = (H t, g (H t)) := jxn t htH
  have kAl : (B p).1 = H t := congrArg Prod.fst hBp
  have hgp : Ql ℝ g (B p).1 := by
    rw [kAl]
    exact ((hg _ (H.map_source htH)).contDiffAt
      (H.open_target.mem_nhds (H.map_source htH))).differentiableAt (by simp)
  have cs7 : (B p).2 = g (B p).1 := by rw [hBp]
  have hAd : (A d).2 - deriv f (G t) * (A d).1 = 1 := by simp [d]
  have acX (r : ℝ) : p + r • d = A.symm (G t, f (G t) + r) := by
    apply A.injective
    rw [map_add, map_smul, hAp, A.apply_symm_apply]
    simp
  let x : ℝ → ℝ := fun r => (B (p + r • d)).1
  let z : ℝ → ℝ := fun r => (B (p + r • d)).2 - g (x r)
  have hx : ContinuousAt x 0 := by dsimp [x]; fun_prop
  have amE : x 0 = H t := by simpa [x] using kAl
  have hz : ContinuousAt z 0 := by
    have hgc : ContinuousAt g (x 0) := by simpa [x] using hgp.continuousAt
    have hbc : ContinuousAt (fun r : ℝ => (B (p + r • d)).2) 0 := by fun_prop
    exact hbc.sub (hgc.comp (f := x) hx)
  have cUF : z 0 = 0 := by simp [z, x, cs7]
  have aJB : ∀ᶠ r in 𝓝 (0 : ℝ), x r ∈ Ioo γ η :=
    hx.preimage_mem_nhds (isOpen_Ioo.mem_nhds (amE.symm ▸ htB))
  have cd4 : ∀ᶠ r in 𝓝 (0 : ℝ), z r ∈ Ioo (-δB) δB :=
    hz.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [cUF]; exact ⟨by linarith, hδB⟩))
  have eCr : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Ioo (-δA) δA :=
    isOpen_Ioo.mem_nhds ⟨by linarith, hδA⟩
  have adOE (r : ℝ) : p + r • d = B.symm (x r, g (x r) + z r) := by
    apply B.injective
    rw [B.apply_symm_apply]
    apply Prod.ext
    · rfl
    · dsimp [z]
      ring
  have r39 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (p + r • d ∈ C.source ∧ C (p + r • d) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ R) ∧ 0 < z r := by
    filter_upwards [aJB.filter_mono nhdsWithin_le_nhds, cd4.filter_mono nhdsWithin_le_nhds,
      eCr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hxr hzr hrr hrpos
    have r4a := cwX (G t) htA r (abs_lt.mpr hrr)
    have hR : C (p + r • d) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ R := by
      rw [acX]
      exact r4a.2.mpr hrpos
    refine ⟨⟨acX r ▸ r4a.1, hR⟩, ?_⟩
    apply (adOD (x r) hxr (z r) (abs_lt.mpr hzr)).2.mp
    rw [← adOE]
    exact hR
  have kJI : B v = deriv H t • ((1 : ℝ), deriv g (B p).1) := by
    rw [kAl]
    exact hBv
  have eN8 : 0 < (B d).2 - deriv g (H t) * (B d).1 := by
    rw [← kAl]
    apply r0b A B (ne_of_gt a8C) hAv kJI
      (by rw [hAd]; norm_num) hgp cs7
    exact r39.mono (fun _ hr => hr.2)
  have cQJ : 0 < ℓ (B.symm (1, deriv g (H t))) := by
    have he := congrArg (fun y => ℓ (B.symm y)) hBv
    simp only [B.symm_apply_apply, map_smul, smul_eq_mul] at he
    exact (mul_pos_iff_of_pos_left a8C).mp (he ▸ adOB)
  refine ⟨d, ℓ, rfl, ?_, rfl, hAd, eN8, ?_, ?_, cQJ,
    r39.mono (fun _ hr => hr.1)⟩
  · intro hd
    have he := congrArg A hd
    simp [d] at he
  · simp [ℓ, d]
  · simp [ℓ]
end PoincareMT.Topology.Surface.afO
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace aeO.aqm
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qc ℝ (Fin 2)) M] [Qo (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
theorem adQM (d : Bool × Bool) :
    P.bKy d B.scale ⊆ ⋃ i, (B.face i).carrier := by
  rcases d with ⟨d, s⟩
  cases d
  · rw [← P.kzT (s, s)]
    exact (B.jlW (s, s)).trans (subset_iUnion (fun i => (B.face i).carrier) (s, s))
  · rw [← P.kzS (s, s)]
    exact (B.jlU (s, s)).trans (subset_iUnion (fun i => (B.face i).carrier) (s, s))
omit [T2Space M] in
theorem nwU (i : Bool × Bool) (k : Fin 3)
    (hk : k = 1 ∨ k = 2) {S : Set M}
    (hS : ((B.face i).boundary k).map '' Icc (0 : ℝ) 1 = S) :
    ∃ d : Bool × Bool, P.bKy d B.scale = S := by
  rcases hk with rfl | rfl
  · exact ⟨(false, i.2), (P.kzT i B.scale).symm.trans
      ((B.dkX i).symm.trans hS)⟩
  · exact ⟨(true, i.1), (P.kzS i B.scale).symm.trans
      ((B.c8t i).symm.trans hS)⟩
end aeO.aqm
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qc ℝ (Fin 2)) M] [Qo (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adQN {S : Set M}
    (hS : IsPreconnected S) (fq : S ⊆ acU D.centers D.radius)
    (aeu : Disjoint S (D.vertices : Set M)) (a : D.ajr)
    {q : M} (hqS : q ∈ S) (hqa : q ∈ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) :
    S ⊆ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 := by
  classical
  let K : Set M := ⋃ b : {b : D.ajr // b ≠ a},
    (D.edge b.1.1 b.1.2).map '' Icc (0 : ℝ) 1
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun b => (D.i8N b).isClosed)
  have hcover : S ⊆ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 ∪ K := by
    intro z hz
    have hzK := fq hz
    rw [← D.cGI] at hzK
    obtain ⟨b, hb⟩ := mem_iUnion.mp hzK
    by_cases hba : b = a
    · exact Or.inl (hba ▸ hb)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b, hba⟩, hb⟩)
  have kO : S ∩ ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 ∩ K) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hzS, hza, hzK⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp hzK
    have hv := (D.fbo a b b.property.symm ⟨hza, hb⟩).1
    apply disjoint_left.mp aeu hzS
    rcases hv with h | h
    · exact h ▸ (D.g2D a).1
    · exact h ▸ (D.g2D a).2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS _ _
      (D.i8N a).isClosed hK hcover kO with h | h
  · exact h
  · exact False.elim (by
      have hz : q ∈ S ∩ ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 ∩ K) := ⟨hqS, hqa, h hqS⟩
      simp only [kO, notMem_empty] at hz)
omit [T2Space M] in
theorem adQO (a : D.ajr) (b : Bool) :
    Qi (D.ahk a b) := by
  apply (D.c8n a).continuous.comp
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
omit [T2Space M] in
theorem n2W (a : D.ajr) (b : Bool) :
    InjOn (D.ahk a b) (Icc (0 : ℝ) 1) := by
  cases b
  · exact D.bzX a.1 a.2
  · intro s hs t ht heq
    have h := D.bzX a.1 a.2
      (show 1 - s ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.2], by linarith [ht.1]⟩) heq
    linarith
omit [T2Space M] in
theorem r49 (a : D.ajr) (b : Bool) :
    D.ahk a b '' Icc (0 : ℝ) 1 = (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 := by
  cases b
  · rfl
  · simpa only [sub_self] using D.nxJ a 1
omit [T2Space M] in
theorem r4Q (a : D.ajr) : Function.Injective (D.afi a) := by
  intro b c hbc
  have heq := congrArg (fun p : D.vertices => (p : M)) hbc
  cases b <;> cases c
  · rfl
  · exact False.elim (D.r48 a heq)
  · exact False.elim (D.r48 a heq.symm)
  · rfl
omit [T2Space M] in
theorem r5a {p : D.vertices} (a : D.ajr)
    (hp : (p : M) ∈ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) :
    ∃ b : Bool, D.afi a b = p := by
  obtain ⟨t, ht, heq⟩ := hp
  by_cases h0 : t = 0
  · exact ⟨false, Subtype.ext (by simpa [h0, afi] using heq)⟩
  by_cases h1 : t = 1
  · exact ⟨true, Subtype.ext (by simpa [h1, afi] using heq)⟩
  exact False.elim (disjoint_left.mp (D.r46 a)
    ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩, heq⟩ p.property)
omit [T2Space M] in
theorem adQP
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (p : D.vertices) : (P p).carrier ∩ (D.vertices : Set M) ⊆ {(p : M)} := by
  rintro q ⟨hqP, hqV⟩
  by_contra hqp
  have hne : p ≠ ⟨q, hqV⟩ := fun h => hqp (congrArg Subtype.val h).symm
  exact disjoint_left.mp (hdisjoint p ⟨q, hqV⟩ hne) hqP
    ((P ⟨q, hqV⟩).dK7 (P ⟨q, hqV⟩).eld)
theorem r43
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (p : D.vertices) (a : D.ajr) (d : Bool × Bool)
    {ε : ℝ} (hε : 0 < ε) (oT : ε ≤ (P p).width)
    (cut : Bool → ℝ) (j8 : ∀ b, cut b ∈ Ioo (0 : ℝ) 1)
    (hmatch : ∀ b, D.afi a b = p → ∃ e : Bool × Bool,
      (P p).bKy e ε = D.ahk a b '' Icc 0 (cut b))
    {q : M} (hqR : q ∈ (P p).bKy d ε) (hqp : q ≠ (p : M))
    (hqa : q ∈ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) :
    ∃ b : Bool, D.afi a b = p ∧
      q ∈ D.ahk a b '' Icc 0 (cut b) := by
  let S := (P p).bKy d ε \ {(p : M)}
  have gfZ := (P p).adLm d oT
  have cy0 : q ∈ acU D.centers D.radius := by
    rw [← D.cGI]
    exact mem_iUnion.mpr ⟨a, hqa⟩
  have adQQ := (P p).adLo d oT hqR hqp
    ((hlocal p q (gfZ hqR)).mp cy0)
  have fxS : S ⊆ acU D.centers D.radius :=
    fun z hz => (hlocal p z (gfZ hz.1)).mpr (adQQ hz.1)
  have adQR : Disjoint S (D.vertices : Set M) := by
    apply disjoint_left.mpr
    intro z hz hzV
    exact hz.2 (D.adQP P hdisjoint p ⟨gfZ hz.1, hzV⟩)
  have r5b : S ⊆ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 :=
    D.adQN ((P p).adLn d oT)
      fxS adQR a ⟨hqR, hqp⟩ hqa
  have cwt : (p : M) ∈ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 :=
    (closure_minimal r5b (D.i8N a).isClosed)
      ((P p).r2C d hε oT)
  obtain ⟨b, hb⟩ := D.r5a a cwt
  obtain ⟨e, he⟩ := hmatch b hb
  let T := D.ahk a b '' Icc (cut b) 1
  have cAK : IsClosed T :=
    (isCompact_Icc.image (D.adQO a b)).isClosed
  have hzero : D.ahk a b 0 = (p : M) :=
    (D.r36 a b).trans (congrArg Subtype.val hb)
  have hpT : (p : M) ∉ T := by
    rintro ⟨t, ht, heq⟩
    have ht0 := D.n2W a b
      ⟨(j8 b).1.le.trans ht.1, ht.2⟩ (by simp) (heq.trans hzero.symm)
    linarith [(j8 b).1, ht.1]
  obtain ⟨z, hzT, hzS⟩ := mem_closure_iff.mp
    ((P p).r2C d hε oT)
      Tᶜ cAK.isOpen_compl hpT
  have brH := r5b hzS
  rw [← D.r49 a b] at brH
  obtain ⟨t, ht, heq⟩ := brH
  have civ : t ≤ cut b := by
    by_contra h
    exact hzT ⟨t, ⟨(lt_of_not_ge h).le, ht.2⟩, heq⟩
  have hze : z ∈ (P p).bKy e ε := by
    rw [he]
    exact ⟨t, ⟨ht.1, civ⟩, heq⟩
  have hde : d = e := by
    by_contra h
    exact hzS.2 ((P p).nxc h oT ⟨hzS.1, hze⟩)
  exact ⟨b, hb, by simpa only [hde, he] using hqR⟩
theorem nx8
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (cut : D.ajr → Bool → ℝ)
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3))
    (hmatch : ∀ a b, ∃ d : Bool × Bool,
      (P (D.afi a b)).bKy d (B (D.afi a b)).scale =
        D.ahk a b '' Icc 0 (cut a b))
    (p : D.vertices) (a : D.ajr) {q : M}
    (bpi : q ∈ ⋃ i, ((B p).face i).carrier)
    (hqa : q ∈ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) :
    ∃ b : Bool, D.afi a b = p ∧
      q ∈ D.ahk a b '' Icc 0 (cut a b) := by
  by_cases hqp : q = (p : M)
  · obtain ⟨b, hb⟩ := D.r5a a (hqp ▸ hqa)
    refine ⟨b, hb, 0, ⟨le_rfl, (j8 a b).1.le⟩, ?_⟩
    exact (D.r36 a b).trans ((congrArg Subtype.val hb).trans hqp.symm)
  obtain ⟨i, hi⟩ := mem_iUnion.mp bpi
  have cy0 : q ∈ acU D.centers D.radius := by
    rw [← D.cGI]
    exact mem_iUnion.mpr ⟨a, hqa⟩
  have iJg := (hlocal p q ((B p).d1r i hi)).mp cy0
  obtain ⟨d, hd⟩ : ∃ d : Bool × Bool, q ∈ (P p).bKy d (B p).scale := by
    rcases (B p).c1g_sector_sides i hi with hs | hs | hs
    · exact False.elim (disjoint_left.mp ((P p).kzW i) hs iJg)
    · exact ⟨(true, i.1), (P p).kzS i (B p).scale ▸ hs⟩
    · exact ⟨(false, i.2), (P p).kzT i (B p).scale ▸ hs⟩
  apply D.r43 P hdisjoint hlocal p a d
    (B p).iO (B p).c8r.le (cut a)
    (fun b => ⟨(j8 a b).1, (j8 a b).2.trans (by norm_num)⟩) ?_ hd hqp hqa
  intro b hb
  subst p
  exact hmatch a b
section nxL
variable
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (cut : D.ajr → Bool → ℝ)
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3))
    (hmatch : ∀ a b, ∃ d : Bool × Bool,
      (P (D.afi a b)).bKy d (B (D.afi a b)).scale =
        D.ahk a b '' Icc 0 (cut a b))
include hmatch in
theorem r5c (a : D.ajr) (b : Bool) :
    D.ahk a b '' Icc 0 (cut a b) ⊆
      ⋃ i, ((B (D.afi a b)).face i).carrier := by
  obtain ⟨d, hd⟩ := hmatch a b
  rw [← hd]
  exact (B (D.afi a b)).adQM d
include hdisjoint hlocal j8 hmatch in
theorem adQS (a : D.ajr) (b : Bool) :
    (⋃ i, ((B (D.afi a b)).face i).carrier) ∩
      ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) =
        D.ahk a b '' Icc 0 (cut a b) := by
  apply Subset.antisymm
  · rintro q ⟨bpi, hqa⟩
    obtain ⟨c, hc, hqc⟩ := D.nx8
      P B hdisjoint hlocal cut j8 hmatch (D.afi a b) a bpi hqa
    have hcb := D.r4Q a hc
    simpa only [hcb] using hqc
  · intro q hq
    refine ⟨D.r5c P B cut hmatch a b hq, ?_⟩
    rw [← D.r49 a b]
    exact image_mono (Icc_subset_Icc le_rfl ((j8 a b).2.le.trans (by norm_num))) hq
include hdisjoint hlocal j8 hmatch in
theorem adQT (a : D.ajr) :
    (⋃ p, ⋃ i, ((B p).face i).carrier) ∩
      ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) =
        (D.ahk a false '' Icc 0 (cut a false)) ∪
          (D.ahk a true '' Icc 0 (cut a true)) := by
  apply Subset.antisymm
  · rintro q ⟨bpi, hqa⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp bpi
    obtain ⟨b, _, hb⟩ := D.nx8
      P B hdisjoint hlocal cut j8 hmatch p a hp hqa
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · intro q hq
    have ahG (b : Bool) (hb : q ∈ D.ahk a b '' Icc 0 (cut a b)) :
        q ∈ (⋃ p, ⋃ i, ((B p).face i).carrier) ∩
          ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) := by
      have h := (D.adQS P B hdisjoint hlocal cut j8 hmatch a b).symm ▸ hb
      exact ⟨mem_iUnion.mpr ⟨D.afi a b, h.1⟩, h.2⟩
    exact hq.elim (ahG false) (ahG true)
include hdisjoint hlocal j8 hmatch in
theorem r4V (a : D.ajr) :
    (⋃ p, ⋃ i, ((B p).face i).carrier) ∩ D.ele cut a =
      {(D.edge a.1 a.2).map (cut a false),
        (D.edge a.1 a.2).map (1 - cut a true)} := by
  have u7 := D.i8L j8 a
  have hleft : cut a false ∈ Icc (0 : ℝ) 1 :=
    ⟨u7.1.le, u7.2.1.le.trans u7.2.2.le⟩
  have hright : 1 - cut a true ∈ Icc (0 : ℝ) 1 :=
    ⟨u7.1.le.trans u7.2.1.le, u7.2.2.le⟩
  apply Subset.antisymm
  · rintro q ⟨bpi, t, ht, rfl⟩
    have bCe : t ∈ Icc (0 : ℝ) 1 :=
      ⟨hleft.1.trans ht.1, ht.2.trans hright.2⟩
    have u6 := D.adQT P B hdisjoint hlocal cut j8 hmatch a
    have aDQ := u6 ▸ (show (D.edge a.1 a.2).map t ∈
      (⋃ p, ⋃ i, ((B p).face i).carrier) ∩
        ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1) from ⟨bpi, t, bCe, rfl⟩)
    rcases aDQ with h | h
    · obtain ⟨s, hs, heq⟩ := h
      have hst := D.bzX a.1 a.2
        ⟨hs.1, hs.2.trans hleft.2⟩ bCe heq
      have g2C : t = cut a false := le_antisymm (hst ▸ hs.2) ht.1
      exact Or.inl (congrArg (D.edge a.1 a.2).map g2C)
    · rw [D.nxJ] at h
      obtain ⟨s, hs, heq⟩ := h
      have hst := D.bzX a.1 a.2
        ⟨hright.1.trans hs.1, hs.2⟩ bCe heq
      have dUZ : t = 1 - cut a true := le_antisymm ht.2 (hst ▸ hs.1)
      exact Or.inr (mem_singleton_iff.mpr (congrArg (D.edge a.1 a.2).map dUZ))
  · intro q hq
    have ahG (b : Bool) : D.ahk a b (cut a b) ∈
        ⋃ p, ⋃ i, ((B p).face i).carrier := by
      apply mem_iUnion.mpr
      refine ⟨D.afi a b, ?_⟩
      exact D.r5c P B cut hmatch a b
        ⟨cut a b, ⟨(j8 a b).1.le, le_rfl⟩, rfl⟩
    rcases hq with h | h
    · subst q
      exact ⟨ahG false, cut a false, ⟨le_rfl, u7.2.1.le⟩, rfl⟩
    · have hq := mem_singleton_iff.mp h
      subst q
      exact ⟨ahG true, 1 - cut a true, ⟨u7.2.1.le, le_rfl⟩, rfl⟩
include hdisjoint hlocal j8 hmatch in
theorem kAi (a : D.ajr) :
    Disjoint (⋃ p, ⋃ i, ((B p).face i).carrier)
      ((D.edge a.1 a.2).map '' Ioo (cut a false) (1 - cut a true)) := by
  apply disjoint_left.mpr
  rintro q bpi ⟨t, ht, rfl⟩
  have u7 := D.i8L j8 a
  have bCe : t ∈ Icc (0 : ℝ) 1 :=
    ⟨u7.1.le.trans ht.1.le, ht.2.le.trans u7.2.2.le⟩
  have rP := D.r4V P B hdisjoint hlocal cut j8 hmatch a ▸
    (show (D.edge a.1 a.2).map t ∈
      (⋃ p, ⋃ i, ((B p).face i).carrier) ∩ D.ele cut a from
        ⟨bpi, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩)
  rcases rP with h | h
  · have heq := D.bzX a.1 a.2 bCe
      ⟨u7.1.le, u7.2.1.le.trans u7.2.2.le⟩ h
    exact (ne_of_gt ht.1) heq
  · have heq := D.bzX a.1 a.2 bCe
      ⟨u7.1.le.trans u7.2.1.le, u7.2.2.le⟩ (mem_singleton_iff.mp h)
    exact (ne_of_lt ht.2) heq
end nxL
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped ContDiff Topology Manifold
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
private theorem adQl
    {f g : ℝ → Qc ℝ (Fin 2)} (A : Qa ℝ ℝ)
    {ε t : ℝ} (hε : 0 < ε) (hAt : A ε = t)
    (hsource : Icc 0 ε ⊆ A.source) (hmono : StrictMonoOn A A.source)
    (hA : Qk ℝ ∞ A A.source)
    (hf : Ql ℝ f t) (hg : Ql ℝ g ε)
    (heq : EqOn (f ∘ A) g (Icc 0 ε))
    (ℓ : Qc ℝ (Fin 2) →L[ℝ] ℝ) (hnorm : ℓ (deriv g ε) = 1) :
    0 < ℓ (deriv f t) := by
  have hεI : ε ∈ Icc (0 : ℝ) ε := ⟨hε.le, le_rfl⟩
  have hεA := hsource hεI
  have hAd := ((hA ε hεA).contDiffAt (A.open_source.mem_nhds hεA)).differentiableAt (by simp)
  have hfd : HasDerivAt f (deriv f t) (A ε) := hAt ▸ hf.hasDerivAt
  have hcomp : HasDerivWithinAt (f ∘ A) (deriv A ε • deriv f t) (Icc 0 ε) ε :=
    (hfd.scomp ε hAd.hasDerivAt).hasDerivWithinAt
  have hcomp' : HasDerivWithinAt g (deriv A ε • deriv f t) (Icc 0 ε) ε :=
    hcomp.congr_of_mem (fun u hu => (heq hu).symm) hεI
  have hvec : deriv A ε • deriv f t = deriv g ε :=
    (uniqueDiffOn_Icc hε ε hεI).eq_deriv _ hcomp' hg.hasDerivAt.hasDerivWithinAt
  have hmul : deriv A ε * ℓ (deriv f t) = 1 := by
    simpa only [map_smul, smul_eq_mul, hnorm] using congrArg ℓ hvec
  have hnonneg : 0 ≤ deriv A ε := by
    rw [← derivWithin_of_isOpen A.open_source hεA]
    exact hmono.monotoneOn.derivWithin_nonneg
  exact pos_of_mul_pos_right (by rw [hmul]; norm_num) hnonneg
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qj (Qc ℝ (Fin 2)) M] [Qo (𝓡 2) ∞ M]
variable (D : afO (M := M))
omit [T2Space M] in
theorem jla (a : D.ajr) (terminal : Bool) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (D.ahk a terminal) := by
  cases terminal
  · exact D.c8n a
  · exact (D.c8n a).comp ((contDiff_const.sub contDiff_id).contMDiff)
omit [T2Space M] in
theorem adQm (a : D.ajr) (terminal : Bool)
    (x : M) (t : ℝ) :
    deriv (chartAt (Qc ℝ (Fin 2)) x ∘ D.ahk a terminal) t =
      if terminal then
        -deriv (chartAt (Qc ℝ (Fin 2)) x ∘ (D.edge a.1 a.2).map) (1 - t)
      else deriv (chartAt (Qc ℝ (Fin 2)) x ∘ (D.edge a.1 a.2).map) t := by
  cases terminal
  · rfl
  · exact deriv_comp_const_sub
      (f := fun u => chartAt (Qc ℝ (Fin 2)) x ((D.edge a.1 a.2).map u))
      (a := 1) (x := t)
theorem adQn
    {p : M} {P : aeO D.radius p}
    {x : Bool × Bool → M} (B : aeO.aqm P x)
    (s : Bool × Bool) (a : D.ajr) (terminal vertical : Bool)
    {cut : ℝ} (A : Qa ℝ ℝ)
    (hAt : A B.scale = cut) (hsource : Icc 0 B.scale ⊆ A.source)
    (hmono : StrictMonoOn A A.source) (hA : Qk ℝ ∞ A A.source)
    (aak : ∀ u ∈ Icc 0 B.scale, D.ahk a terminal (A u) =
      P.aBb s (if vertical then (0, u) else (u, 0))) :
    ∃ (ℓ : Qc ℝ (Fin 2) →L[ℝ] ℝ) (W : Set (Qc ℝ (Fin 2))),
      IsOpen W ∧
      chartAt (Qc ℝ (Fin 2)) (x s) (D.ahk a terminal cut) ∈ W ∧
      0 < ℓ (deriv (chartAt (Qc ℝ (Fin 2)) (x s) ∘
        D.ahk a terminal) cut) ∧
      (if terminal then
        ℓ (deriv (chartAt (Qc ℝ (Fin 2)) (x s) ∘
          (D.edge a.1 a.2).map) (1 - cut)) < 0
       else 0 < ℓ (deriv (chartAt (Qc ℝ (Fin 2)) (x s) ∘
          (D.edge a.1 a.2).map) cut)) ∧
      (∀ t : ℝ, ℓ ((1 - t) • B.aC0 s (B.scale, 0) +
        t • B.aC0 s (0, B.scale) -
          chartAt (Qc ℝ (Fin 2)) (x s) (D.ahk a terminal cut)) = 0) ∧
      ∀ q ∈ (B.face s).carrier,
        chartAt (Qc ℝ (Fin 2)) (x s) q ∈ W →
        ℓ (chartAt (Qc ℝ (Fin 2)) (x s) q -
          chartAt (Qc ℝ (Fin 2)) (x s) (D.ahk a terminal cut)) ≤ 0 := by
  let c := chartAt (Qc ℝ (Fin 2)) (x s)
  let F := B.aC0 s
  let axis : ℝ → ℝ × ℝ := fun u => if vertical then (0, u) else (u, 0)
  let g : ℝ → Qc ℝ (Fin 2) := F ∘ axis
  have hεI : B.scale ∈ Icc (0 : ℝ) B.scale := ⟨B.iO.le, le_rfl⟩
  have mJ : ContDiff ℝ ∞ axis := by cases vertical <;> dsimp [axis] <;> fun_prop
  have r4W : axis B.scale ∈ F.source := by
    apply B.crE s
    cases vertical <;> simp [axis, B.iO.le]
  have apm (u : ℝ) (hu : u ∈ Icc (0 : ℝ) B.scale) :
      g u = c (P.aBb s (axis u)) := by
    cases vertical
    · exact B.dyp s u hu
    · exact B.dyq s u hu
  have hbase : g B.scale = c (D.ahk a terminal cut) := by
    rw [apm _ hεI, ← aak _ hεI, hAt]
  have adQo : D.ahk a terminal cut ∈ (B.face s).carrier := by
    rw [← hAt, aak _ hεI]
    cases vertical
    · exact B.jlU s ⟨B.scale, hεI, rfl⟩
    · exact B.jlW s ⟨B.scale, hεI, rfl⟩
  have r4X := B.cGO s adQo
  have hf : Ql ℝ (c ∘ D.ahk a terminal) cut := by
    have hs : Qk ℝ ∞ (c ∘ D.ahk a terminal)
        (D.ahk a terminal ⁻¹' c.source) :=
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x s)).comp
        (D.jla a terminal).contMDiffOn (fun _ ht => ht)).contDiffOn
    exact ((hs cut r4X).contDiffAt
      ((c.open_source.preimage (D.jla a terminal).continuous).mem_nhds
        r4X)).differentiableAt (by simp)
  have hg : Ql ℝ g B.scale :=
    (((B.jlN s _ r4W).contDiffAt
      (F.open_source.mem_nhds r4W)).differentiableAt (by simp)).comp
        B.scale ((mJ.differentiable (by simp)) B.scale)
  have heq : EqOn ((c ∘ D.ahk a terminal) ∘ A) g (Icc 0 B.scale) := by
    intro u hu
    change c (D.ahk a terminal (A u)) = g u
    rw [apm u hu, aak u hu]
  obtain ⟨ℓ, W, hnorm, ahd, hW, gWA, _, hcap⟩ :=
    oIu F (B.jlN s) (B.kQ8 s)
      B.iO (B.crE s) (B.fbs s) vertical
  have a3U : ℓ (deriv g B.scale) = 1 := by
    cases vertical <;> exact hnorm
  have hpos := adQl A B.iO hAt hsource hmono hA hf hg heq ℓ a3U
  have aYT : (if vertical then F (0, B.scale) else F (B.scale, 0)) =
      c (D.ahk a terminal cut) := by
    cases vertical <;> exact hbase
  refine ⟨ℓ, W, hW, aYT ▸ gWA, hpos, ?_, ?_, ?_⟩
  · have h := hpos
    rw [D.adQm] at h
    cases terminal
    · exact h
    · simpa only [Bool.true_eq, ite_true, map_neg, neg_pos] using h
  · intro t
    change ℓ ((1 - t) • F (B.scale, 0) + t • F (0, B.scale) - _) = 0
    rw [← aYT]
    cases vertical
    · have heq : (1 - t) • F (B.scale, 0) + t • F (0, B.scale) - F (B.scale, 0) =
          t • (F (0, B.scale) - F (B.scale, 0)) := by module
      have hd : ℓ (F (0, B.scale) - F (B.scale, 0)) = 0 := ahd
      simp only [Bool.false_eq_true, ite_false, heq, map_smul, hd, smul_zero]
    · have heq : (1 - t) • F (B.scale, 0) + t • F (0, B.scale) - F (0, B.scale) =
          (1 - t) • (F (B.scale, 0) - F (0, B.scale)) := by module
      have hd : ℓ (F (B.scale, 0) - F (0, B.scale)) = 0 := ahd
      simp only [ite_true, heq, map_smul, hd, smul_zero]
  · intro q hq hqW
    rw [B.jlJ s] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    have eRd : z ∈ c.target := by
      obtain ⟨u, hu, rfl⟩ := hz
      exact B.fbt s ((B.aC0 s).map_source (B.crE s hu))
    have hc : c (c.symm z) = z := c.right_inv eRd
    change ℓ (c (c.symm z) - c (D.ahk a terminal cut)) ≤ 0
    rw [hc, ← aYT]
    change c (c.symm z) ∈ W at hqW
    exact hcap z ⟨by simpa only [hc] using hqW, hz⟩
end afO
end PoincareMT.Topology.Surface
end
