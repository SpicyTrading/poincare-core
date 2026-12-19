/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Finite.Sum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Max
import PoincareCore.Part097
import PoincareCore.Part098
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => DecidableEq
local notation:max "Qi" => Continuous
local notation:max "Qj" => AddCircle
local notation:max "Qk" => IsManifold
local notation:max "Ql" => Diffeomorph
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => SimplyConnectedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Geometry
namespace Set
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qa X] [Qb ℝ X] {d q : Set X}
theorem c8.isCompact (hd : c8 E d q) : Qf d := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hd
  rw [← oD]
  exact K.adC hK
theorem c8.sdiff_nonempty (hd : c8 E d q) :
    (d \ q).Nonempty := by
  obtain ⟨_, C, _, _, ⟨y, hy⟩, e, _, heb⟩ := hd
  let z : C := ⟨y, interior_subset hy⟩
  refine ⟨e.symm z, (e.symm z).property, ?_⟩
  intro hq
  have cW := (heb (e.symm z)).mp hq
  rw [e.apply_symm_apply] at cW
  exact cW.2 hy
theorem c8.closure_sdiff (hd : c8 E d q) :
    closure (d \ q) = d := by
  have hdc := hd.isCompact.isClosed
  obtain ⟨_, C, hC, hcv, hne, e, _, heb⟩ := hd
  let I : Set C := (Subtype.val : C → E) ⁻¹' interior C
  have e0o : (Subtype.val : C → E) '' I = interior C :=
    image_preimage_eq_of_subset (by simpa using (interior_subset : interior C ⊆ C))
  have e0p : closure I = univ := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, e0o,
      hcv.closure_interior_eq_closure_of_nonempty_interior hne, hC.isClosed.closure_eq]
    ext x
    simp only [mem_preimage, x.property, mem_univ]
  let g : C → X := fun y => e.symm y
  have hgc : Qi g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = d \ q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(e.symm y).property, ?_⟩
      intro hq
      have hf := (heb (e.symm y)).mp hq
      rw [e.apply_symm_apply] at hf
      exact hf.2 hy
    · intro hx
      let z : d := ⟨x, hx.1⟩
      refine ⟨e z, ?_, by simp [g, z]⟩
      by_contra hi
      exact hx.2 ((heb z).mpr ⟨subset_closure (e z).property, hi⟩)
  apply Subset.antisymm (closure_minimal sdiff_subset hdc)
  intro x hx
  have him : x ∈ g '' closure I := by
    rw [e0p]
    exact ⟨e ⟨x, hx⟩, mem_univ _, by simp [g]⟩
  rw [← hgI]
  exact image_closure_subset_closure_image hgc him
theorem c8.qZD (hd : c8 E d q)
    {s : Set X} (hds : d ⊆ s) :
    closure ((Subtype.val : s → X) ⁻¹' (d \ q)) = (Subtype.val : s → X) ⁻¹' d := by
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by simpa using (sdiff_subset.trans hds : d \ q ⊆ s)),
    hd.closure_sdiff]
end Set
end
section
open Set Geometry
namespace Set
variable {V X Y : Type*}
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qa X] [Qb ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qb ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.dgR
    {b d q : Set X} {B D Q : Set Y}
    (hb : c8 V b q) (hB : c8 V B Q)
    (hinter : b ∩ d = q) (aDG : B ∩ D = Q)
    (e : d ≃ₜ D) (he : e.f8)
    (hmem : ∀ x : d, (x : X) ∈ q ↔ (e x : Y) ∈ Q) :
    ∃ H : (b ∪ d : Set X) ≃ₜ (B ∪ D : Set Y), H.f8 ∧
      (∀ x : d, H ⟨x, Or.inr x.property⟩ = ⟨e x, Or.inr (e x).property⟩) ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ b ↔ (H x : Y) ∈ B) ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ d ↔ (H x : Y) ∈ D) := by
  have eiV := hb
  have bjN := he
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKb, _⟩, _⟩, _⟩ := eiV
  obtain ⟨_, ⟨J, hJ, hJd, _⟩, _⟩ := bjN
  obtain ⟨L, hL, hLq⟩ := K.a2f J hK hJ
  rw [hKb, hJd, hinter] at hLq
  have hqd : q ⊆ d := by rw [← hinter]; exact inter_subset_right
  have hQD : Q ⊆ D := by rw [← aDG]; exact inter_subset_right
  let eq := e.aqz hqd hQD hmem
  have heq : eq.f8 := he.aqz hqd hQD hmem L hL hLq
  obtain ⟨eb, heb, i4C, ac4Q⟩ := hb.exists_extension hB eq heq
  have adq (x : b) : (x : X) ∈ d ↔ (eb x : Y) ∈ D := by
    have hx : (x : X) ∈ d ↔ (x : X) ∈ q := by
      rw [← hinter]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (eb x : Y) ∈ Q ↔ (eb x : Y) ∈ D := by
      rw [← aDG]
      simp only [mem_inter_iff, (eb x).property, true_and]
    exact hx.trans ((ac4Q x).trans hy)
  have hagree (x : X) (hxb : x ∈ b) (hxd : x ∈ d) :
      (eb ⟨x, hxb⟩ : Y) = e ⟨x, hxd⟩ := by
    have hxq : x ∈ q := hinter ▸ And.intro hxb hxd
    exact congrArg (fun y : B => (y : Y)) (i4C ⟨x, hxq⟩)
  obtain ⟨H, hH, hHb, hHd⟩ := Homeomorph.a8h eb e heb he adq hagree
  have aas (x : d) : H ⟨x, Or.inr x.property⟩ =
      ⟨e x, Or.inr (e x).property⟩ := Subtype.ext (hHd x)
  exact ⟨H, hH, aas,
    H.aH0 eb subset_union_left subset_union_left
      (fun x => Subtype.ext (hHb x)),
    H.aH0 e subset_union_right subset_union_right aas⟩
end Set
end
section
open Set Geometry
namespace Set
variable {X : Type*} [Qa X] [Qb ℝ X]
theorem c8.brT {d b : Set X}
    (hd : c8 ℝ d b) :
    ∃ x y : X, x ≠ y ∧ b = {x, y} := by
  obtain ⟨hb, C, hC, hcv, hne, e, _, heb⟩ := hd
  have hCI : C = Icc (sInf C) (sSup C) :=
    eq_Icc_of_connected_compact (hcv.isConnected (hne.mono interior_subset)) hC
  have hlt : sInf C < sSup C := by
    rw [hCI, interior_Icc] at hne
    exact nonempty_Ioo.mp hne
  have cW : frontier C = {sInf C, sSup C} :=
    (congrArg frontier hCI).trans (frontier_Icc hlt.le)
  let a : C := ⟨sInf C, hCI.symm.subset ⟨le_rfl, hlt.le⟩⟩
  let z : C := ⟨sSup C, hCI.symm.subset ⟨hlt.le, le_rfl⟩⟩
  let x := e.symm a
  let y := e.symm z
  have hxy : (x : X) ≠ (y : X) := by
    intro h
    have h' : x = y := Subtype.ext h
    have h'' := congrArg (fun w : d => (e w : ℝ)) h'
    change (e (e.symm a) : ℝ) = (e (e.symm z) : ℝ) at h''
    rw [e.apply_symm_apply, e.apply_symm_apply] at h''
    exact hlt.ne h''
  refine ⟨x, y, hxy, ?_⟩
  ext w
  constructor
  · intro hw
    have hwf := (heb ⟨w, hb hw⟩).mp hw
    rw [cW] at hwf
    rcases hwf with hwf | hwf
    · have hew : e ⟨w, hb hw⟩ = a := Subtype.ext hwf
      have h := congrArg (fun u : C => (e.symm u : X)) hew
      exact Or.inl (by simpa only [e.symm_apply_apply] using h)
    · have hew : e ⟨w, hb hw⟩ = z := Subtype.ext hwf
      have h := congrArg (fun u : C => (e.symm u : X)) hew
      refine Or.inr ?_
      change w = (e.symm z : X)
      simpa only [e.symm_apply_apply] using h
  · rintro (rfl | rfl)
    · apply (heb x).mpr
      change (e (e.symm a) : ℝ) ∈ frontier C
      rw [e.apply_symm_apply, cW]
      exact Or.inl rfl
    · apply (heb y).mpr
      change (e (e.symm z) : ℝ) ∈ frontier C
      rw [e.apply_symm_apply, cW]
      exact Or.inr rfl
theorem c8.i1y {d b : Set X}
    (hd : c8 ℝ d b) : b.ncard = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := hd.brT
  exact ncard_pair hxy
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.ac4O
    {S C : Set E} {T : Set F} {e : S ≃ₜ frontier T} (he : e.f8)
    (hcv : Convex ℝ C) (hC0 : (0 : E) ∈ interior C)
    (hSC : S ⊆ frontier C) (hne : S.Nonempty)
    (hT : Qf T) (bun : Convex ℝ T) (hT0 : (0 : F) ∈ interior T) :
    ∃ H : (convexJoin ℝ {0} S) ≃ₜ T, H.f8 ∧
      ∀ x : S, H ⟨x, subset_convexJoin_right (singleton_nonempty 0) x.property⟩ =
        ⟨e x, hT.isClosed.frontier_subset (e x).property⟩ := by
  classical
  obtain ⟨f, ⟨K, hK, hKs, hf⟩, hef⟩ := he
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hKs ▸ hx⟩ = e ⟨y, hKs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hf.afc hinj
  have hLs : L.space = frontier T := by
    rw [hf.akX, hKs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have aS4 := K.cLu hcv hC0
    (hKs.subset.trans hSC)
  have bc9 : InjOn (NormedSpace.normalize : E → E) K.space :=
    (hcv.bNb hC0).mono (hKs.subset.trans hSC)
  have a51 := L.cLu bun hT0 hLs.subset
  have bGU : InjOn (NormedSpace.normalize : F → F) L.space :=
    (bun.bNb hT0).mono hLs.subset
  have c5R : (K.aNl aS4 bc9).space = convexJoin ℝ {0} S := by
    rw [K.coL aS4 bc9 (hKs.symm ▸ hne), hKs]
  have cU1 := L.ei6 a51 bGU hT bun hT0 hLs
  obtain ⟨H, hH, hbase⟩ := hf.rMY hinj hK aS4 bc9 a51 bGU
  let G := (Homeomorph.setCongr c5R.symm).trans
    (H.trans (Homeomorph.setCongr cU1))
  refine ⟨G, hH.setCongr c5R cU1, fun x => ?_⟩
  apply Subtype.ext
  change (H ⟨x, _⟩ : F) = e x
  exact (hbase ⟨x, hKs.symm ▸ x.property⟩).trans (hef x).symm
theorem f8.iPf
    {S C : Set E} {T : Set F} {e : S ≃ₜ frontier T} (he : e.f8)
    (hcv : Convex ℝ C) (hC0 : (0 : E) ∈ interior C)
    (hSC : S ⊆ frontier C) (hne : S.Nonempty)
    (hT : Qf T) (bun : Convex ℝ T) (bqc : (interior T).Nonempty) :
    c8 F (convexJoin ℝ {0} S) S := by
  obtain ⟨p, hp⟩ := bqc
  let a : F ≃ᴬ[ℝ] F := ContinuousAffineEquiv.constVAdd ℝ F (-p)
  have ha0 : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have hTa : Qf (a '' T) := hT.image a.continuous
  have rN0 : Convex ℝ (a '' T) := bun.affine_image a.toAffineEquiv.toAffineMap
  have rN1 : (0 : F) ∈ interior (a '' T) := by
    change (0 : F) ∈ interior (a.toHomeomorph '' T)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hp, ha0⟩
  have cW : a '' frontier T = frontier (a '' T) := a.toHomeomorph.image_frontier T
  let d := e.trans (a.toHomeomorph.image (frontier T))
  have hd : d.f8 := by
    obtain ⟨f, hf, hef⟩ := he
    refine ⟨a ∘ f, hf.postcomp a.toContinuousAffineMap, fun x => ?_⟩
    change a (e x) = a (f x)
    rw [hef]
  let d' := d.trans (Homeomorph.setCongr cW)
  have hd' : d'.f8 := hd.setCongr rfl cW
  obtain ⟨H, hH, hbase⟩ := hd'.ac4O
    hcv hC0 hSC hne hTa rN0 rN1
  have rN2 : S ⊆ convexJoin ℝ {0} S :=
    subset_convexJoin_right (singleton_nonempty 0)
  exact ⟨rN2, a '' T, hTa, rN0, ⟨0, rN1⟩, H, hH,
    H.aH0 d' rN2 hTa.isClosed.frontier_subset hbase⟩
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem iYy
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E) {x : E}
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (aga : x ∈ interior K.space) :
    K.d0U (Module.finrank ℝ E) s := by
  classical
  obtain ⟨t, ht, hst, htcard⟩ :=
    K.iYw hK hs
      ⟨x, intrinsicInterior_subset hxs, aga⟩
  obtain ⟨p, hps, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hst (show s.card + 1 = t.card by omega))
  have acXD : p ∈ t := by rw [← hpt]; exact Finset.mem_insert_self p s
  let i : t := ⟨p, acXD⟩
  let b : AffineBasis t ℝ E := (K.indep ht).bY5 htcard
  have jU : EqOn (b.coord i) (AffineMap.const ℝ E 0) (s : Set E) := by
    intro v hv
    have hiv : i ≠ (⟨v, hst hv⟩ : t) := by
      intro he
      have hpv : p = v := congrArg Subtype.val he
      exact hps (hpv.symm ▸ hv)
    change b.coord i (b ⟨v, hst hv⟩) = 0
    exact b.coord_apply_ne hiv
  have hxi : b.coord i x = 0 := AffineMap.eqOn_affineSpan jU
    (convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs))
  let T : Set (Finset E) := {u | u ∈ K.faces ∧ x ∉ convexHull ℝ (u : Set E)}
  have hT : T.Finite := hK.subset (fun _ hu => hu.1)
  let B : Set E := ⋃ u ∈ T, convexHull ℝ (u : Set E)
  have hB : IsClosed B :=
    (hT.isCompact_biUnion (fun u _ => u.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxB : x ∉ B := by
    intro hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    exact hu.2 hxu
  let U := interior K.space \ B
  have hU : IsOpen U := isOpen_interior.sdiff hB
  have hxU : x ∈ U := ⟨aga, hxB⟩
  have dTD : x ∈ intrinsicInterior ℝ U :=
    interior_subset_intrinsicInterior (hU.interior_eq.symm ▸ hxU)
  have hdir : x - b i ∈ (affineSpan ℝ U).direction := by
    rw [hU.affineSpan_eq_top ⟨x, hxU⟩, AffineSubspace.direction_top]
    trivial
  obtain ⟨r, hr, hrU⟩ := f6M dTD hdir
  let z := r • (x - b i) + x
  have hzi : b.coord i z = -r := by
    change b.coord i (r • (x -ᵥ b i) +ᵥ x) = -r
    rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub,
      hxi, b.coord_apply_eq]
    simp
  obtain ⟨u, hu, hucard, hzu⟩ := K.dZM hK hrU.1
  have hxu : x ∈ convexHull ℝ (u : Set E) := by
    by_contra hnot
    exact hrU.2 (mem_iUnion₂.mpr ⟨u, ⟨hu, hnot⟩, hzu⟩)
  have hsu : s ⊆ u := K.aIr hs hu hxs hxu
  refine ⟨t, ht, u, hu, hst, hsu, htcard, hucard, ?_⟩
  intro htu
  have hzt : z ∈ convexHull ℝ (range b) := by
    simpa only [b, AffineIndependent.iZh, htu] using hzu
  have hnonneg := (b.convexHull_eq_nonneg_coord ▸ hzt) i
  rw [hzi] at hnonneg
  linarith
theorem acXE
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (_hcv : Convex ℝ K.space) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E) {x : E}
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (aga : x ∈ interior K.space) :
    K.d0U (Module.finrank ℝ E) s :=
  K.iYy hK hs hcard hxs aga
theorem acXF
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcv : Convex ℝ K.space) {s : Finset E} (hs : s ∈ K.faces)
    (hcard : s.card = Module.finrank ℝ E)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    K.d0U (Module.finrank ℝ E) s := by
  obtain ⟨x, hxs, aga⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      isOpen_interior nZ
  exact K.acXE hK hcv hs hcard hxs aga
end Geometry.SimplicialComplex
end
section
open Set ContinuousLinearMap AbstractSimplicialComplex
open scoped Pointwise
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qh E] [Qa F] [Qb ℝ F]
theorem acXY (K : SimplicialComplex ℝ E)
    (hv : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E))
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ))
    (Q : cjp ((affineSpan ℝ (s : Set E)).direction.cWO J)
      (K.ags s).space) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (K.ags s).space,
      ∀ y ∈ (K.ags s).space, c * ‖x - y‖ ≤ ‖Q.val x - Q.val y‖ := by
  let L := (affineSpan ℝ (s : Set E)).direction
  let S := (K.ags s).space
  let N := L.cWN p '' S
  let R : g0w J N L := K.rLX hs p J Q
  let blocks := rLY J N R
  have zF : R.val = cNe blocks.1.val blocks.2.val :=
    R.val.nlW
      (nlX J R.val R.property.1)
  have hlin := K.iZq hv hs hp
  let : Finite (K.aaQ s).vertices :=
    finite_of_fin_dim_affineIndependent ℝ hlin.affineIndependent
  let v := K.koL hv hs hp
  have hnormal : N = v.cone.space := K.m7v hv hs hp
  have hinj : InjOn blocks.1.val v.cone.space := hnormal ▸ blocks.1.property.2
  obtain ⟨c, hc, hb⟩ :=
    v.rHl hlin blocks.1.val hinj
  have hbN : ∀ x ∈ N, ∀ y ∈ N, c * ‖x - y‖ ≤ ‖blocks.1.val x - blocks.1.val y‖ := by
    rwa [← hnormal] at hb
  obtain ⟨d, hd, hdc⟩ := acXZ
    blocks.1.val blocks.2.val hc hbN
  have hsubset : (fun x => L.dKE (x - p)) '' S ⊆ N ×ˢ (univ : Set L) := by
    rw [show N ×ˢ (univ : Set L) =
      L.rLZ p '' (S + (L : Set E)) from
        (L.rL0 p S).symm]
    apply image_mono
    intro x hx
    exact ⟨x, hx, 0, L.zero_mem, add_zero x⟩
  apply L.dKE.acPd Q.val p hd
  intro x hx y hy
  have h := hdc x (hsubset hx) y (hsubset hy)
  rw [← zF] at h
  exact h
theorem acXV
    (K : SimplicialComplex ℝ E) (hv : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {p : E}
    (hp : p ∈ affineSpan ℝ (s : Set E))
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ))
    (Q : E →L[ℝ] (F × (affineSpan ℝ (s : Set E)).direction))
    (hQ : Function.RightInverse ((affineSpan ℝ (s : Set E)).direction.cWO J) Q) :
    Q.ker.aHD (K.ags s).space ↔
      InjOn Q (K.ags s).space := by
  constructor
  · intro h
    exact h.injOn Q rfl
  · intro h
    obtain ⟨c, hc, hb⟩ := K.acXY hv hs hp J ⟨Q, hQ, h⟩
    exact Submodule.niF Q hc hb
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acYh
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hdim : ∀ s ∈ J.faces, s.card ≤ 2) {q : E}
    (hq : q ∈ J.space) (hqv : q ∉ J.vertices) :
    ∃! s : Finset E, s ∈ J.faces ∧ s.card = 2 ∧
      q ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨s, hs, hqs⟩ := J.aYl hJ hq
  have hcpos := Finset.card_pos.mpr (J.nonempty_of_mem_faces hs)
  have rfC := hdim s hs
  have hcne : s.card ≠ 1 := by
    intro h
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    have ekh : q = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        (intrinsicInterior_subset hqs)
    exact hqv (ekh.symm ▸ hs)
  have hcard : s.card = 2 := by omega
  refine ⟨s, ⟨hs, hcard, hqs⟩, ?_⟩
  rintro t ⟨ht, htc, hqt⟩
  exact Finset.eq_of_subset_of_card_le
    (J.aIr ht hs hqt (intrinsicInterior_subset hqs)) (by omega)
variable [FiniteDimensional ℝ E] [Qh E]
theorem abBU
    (J R B : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hdim : ∀ s ∈ J.faces, s.card ≤ 2) (hBR : B ≤ R) (hB : B.space = J.space)
    (Q : {s : J.faces // s.val.card = 2} → SimplicialComplex ℝ E)
    (hQR : ∀ s, Q s ≤ R)
    (hQ : ∀ s, (Q s).space = convexHull ℝ (s.val.val : Set E))
    (Z : Set E) (aeu : Disjoint J.vertices Z)
    (hmarks : ∀ s ∈ J.faces, s.card = 2 →
      ∀ x ∈ convexHull ℝ (s : Set E), x ∈ Z →
      ∀ y ∈ convexHull ℝ (s : Set E), y ∈ Z → x = y) :
    ∀ s ∈ B.faces, s.card = 2 → ∃ q ∈ s, q ∉ Z := by
  intro s hs hcard
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  by_cases hu : u ∉ Z
  · exact ⟨u, by simp, hu⟩
  by_cases hv : v ∉ Z
  · exact ⟨v, by simp, hv⟩
  have huZ : u ∈ Z := not_not.mp hu
  have hvZ : v ∈ Z := not_not.mp hv
  have huJ : u ∈ J.space := hB.subset
    (B.convexHull_subset_space hs (subset_convexHull ℝ _ (by simp)))
  have iXz : u ∉ J.vertices := fun h => disjoint_left.mp aeu h huZ
  obtain ⟨e, ⟨he, bgi, hue⟩, _⟩ :=
    J.acYh hJ hdim huJ iXz
  let i : {s : J.faces // s.val.card = 2} := ⟨⟨e, he⟩, bgi⟩
  have hsQ := J.rL2 R B (Q i) hJ hdim hBR
    (hQR i) hB.subset he bgi (hQ i) hue hs (by simp)
  have huQ : u ∈ convexHull ℝ (e : Set E) := (hQ i).subset
    ((Q i).convexHull_subset_space hsQ (subset_convexHull ℝ _ (by simp)))
  have hvQ : v ∈ convexHull ℝ (e : Set E) := (hQ i).subset
    ((Q i).convexHull_subset_space hsQ (subset_convexHull ℝ _ (by simp)))
  exact (huv (hmarks e he bgi u huQ huZ v hvQ hvZ)).elim
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qh E]
theorem kdz
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (q : K.vertices) (hq : A q = 0)
    (hacc : (q : E) ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ v : K.vertices, K.lJ.pZ.Adj q v ∧ 0 < A v := by
  obtain ⟨ε, hε, iJ⟩ := K.b3e hK q.property
  obtain ⟨x, apn, hxK, hxA⟩ := mem_closure_iff.mp hacc (Metric.ball q ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (iJ ⟨hxK, apn⟩)
  have mo : ∃ v ∈ s, 0 < A v := by
    by_contra h
    push_neg at h
    have hbound : convexHull ℝ (s : Set E) ⊆ {y | A y ≤ 0} :=
      convexHull_min (fun y hy => h y hy) ((convex_Iic (0 : ℝ)).affine_preimage A)
    exact (show 0 < A x from hxA).not_ge (hbound hxs)
  obtain ⟨v, hv, hvA⟩ := mo
  have hvK : v ∈ K.vertices := K.down_closed hs.1
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hqv : (q : E) ≠ v := by
    intro h
    exact hvA.ne' (h ▸ hq)
  refine ⟨⟨v, hvK⟩, ⟨fun h => hqv (congrArg Subtype.val h), ?_⟩, hvA⟩
  change ({q, (⟨v, hvK⟩ : K.vertices)} : Finset K.vertices).map
    (Function.Embedding.subtype _) ∈ K.faces
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
  apply K.down_closed hs.2 ?_ (Finset.insert_nonempty _ _)
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp hy).symm ▸ hv)
variable [FiniteDimensional ℝ E]
theorem gSF
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ᵃ[ℝ] ℝ) (f : E → ℝ)
    (hconn : IsPreconnected (K.space ∩ {x | 0 < A x}))
    (hpos : ∀ v ∈ K.vertices, 0 < A v → 0 < f v)
    (hneg : ∀ v ∈ K.vertices, A v < 0 → f v < 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 →
      v ∈ closure (K.space ∩ {x | 0 < A x})) :
    (K.lJ.pZ.induce
      {v : K.vertices | 0 < f (v : E)}).Preconnected := by
  have r7 := K.acYI hK A hconn
  apply r7.acYJ
  · exact fun v hv => hpos v v.property hv
  · intro q hqf bEZ
    have hqA : A q = 0 := le_antisymm (le_of_not_gt bEZ) (le_of_not_gt (fun h =>
      (hneg q q.property h).not_ge (show 0 ≤ f q from hqf.le)))
    obtain ⟨v, hqv, hvA⟩ := K.kdz hK A q hqA
      (hzero q q.property hqA)
    exact ⟨v, hvA, hqv⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Qh E]
theorem abTp (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (f : E →ᵃ[ℝ] F)
    (hf : ∀ x ∈ s, f x = 0) {u v : E}
    (ace : (K.aaQ s).faces = {({u} : Finset E), {v}}) :
    f '' (K.ags s).space = gXA (f u) (f v) := by
  rw [K.nlU hs f hf, ace]
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp hy
    rcases ht with rfl | rfl | rfl
    · have hy0 : y = 0 := by simpa only [Finset.coe_empty, image_empty,
        insert_empty_eq, convexHull_singleton, mem_singleton_iff] using hyt
      subst y
      exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inl (by
        simpa only [Finset.coe_singleton, image_singleton, convexHull_pair] using hyt)
    · exact Or.inr (by
        simpa only [Finset.coe_singleton, image_singleton, convexHull_pair] using hyt)
  · rintro (hy | hy)
    · refine mem_iUnion₂.mpr ⟨{u}, Or.inr (Or.inl rfl), ?_⟩
      simpa only [Finset.coe_singleton, image_singleton, convexHull_pair] using hy
    · refine mem_iUnion₂.mpr ⟨{v}, Or.inr (Or.inr rfl), ?_⟩
      simpa only [Finset.coe_singleton, image_singleton, convexHull_pair] using hy
theorem abTs (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (f : E →ᵃ[ℝ] F)
    (hf : ∀ x ∈ s, f x = 0) (ace : (K.aaQ s).faces = ∅) :
    f '' (K.ags s).space = {0} := by
  rw [K.nlU hs f hf, ace]
  simp only [insert_empty_eq, mem_singleton_iff, iUnion_iUnion_eq_left,
    Finset.coe_empty, image_empty, convexHull_singleton]
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
theorem kkr
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hcodim : Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction + 1 <
      Module.finrank ℝ E)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    IsConnected (K.aaQ s).space := by
  obtain ⟨x, hxs, aga⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      isOpen_interior nZ
  let xK : K.space := ⟨x, interior_subset aga⟩
  have ab8 : (K.ags s).space ∈ 𝓝[K.space] x := by
    rw [← map_nhds_subtype_val xK]
    exact K.dto hK hs xK hxs
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp aga)] at ab8
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ab8
  let A := affineSpan ℝ (s : Set E)
  let B := Metric.ball x ε \ (A : Set E)
  let D := (K.ags s).space \ (A : Set E)
  have hBD : B ⊆ D := fun _ hy => ⟨hball hy.1, hy.2⟩
  have hconn : IsConnected B := by
    simpa only [B, iUnion_const] using
      (AffineSubspace.gRD (fun _ : Unit => A)
        (fun _ => hcodim) Metric.isOpen_ball (convex_ball x ε)
        ⟨x, Metric.mem_ball_self hε⟩).isConnected
  obtain ⟨R, bFH, czZ, fs9⟩ := K.kdw hK s
  have himage : R '' B = (K.aaQ s).space := by
    apply subset_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact czZ (hBD hy)
    · intro y hy
      have iJ : ∀ᶠ r : ℝ in 𝓝[>] 0,
          AffineMap.lineMap x y r ∈ Metric.ball x ε :=
        AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
          (by simpa using Metric.ball_mem_nhds x hε)
      obtain ⟨r, ckX, hr⟩ := (iJ.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      obtain ⟨hrD, hrR⟩ := fs9 x (intrinsicInterior_subset hxs) y hy r
        ⟨hr.1, hr.2.le⟩
      exact ⟨AffineMap.lineMap x y r, ⟨ckX, hrD.2⟩, hrR⟩
  rw [← himage]
  exact hconn.image R (bFH.mono hBD)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qh E] [Qd X]
theorem aayT
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    {R : Set X} (g : E → R) (HB : A.space ≃ₜ frontier R)
    (hHB : ∀ z : A.space, (HB z : X) = (g z : X))
    {p : E} (hp : p ∈ A.vertices) (B : Qc X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : V3 →ᴬ[ℝ] V2) (q : Qc A.space V2),
      (∀ z : A.space, (z : E) ∈ (A.jZ p).space → z ∈ q.source) ∧
      (∀ z : A.space, q z = r (B (g z))) ∧
      (A.jZ p).n9 (fun z => r (B (g z))) := by
  have ab8 : A.jZ p ≤ K.jZ p :=
    fun _ hs => ⟨hAK hs.1, hAK hs.2⟩
  have hpA : p ∈ A.space := A.vertices_subset_space hp
  have a7e : {p} ∈ A.faces := hp
  have aJo : p ∈ (A.jZ p).space := by
    apply (A.jZ p).convexHull_subset_space (s := {p})
    · exact ⟨a7e, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        using a7e⟩
    · simp
  have hpB := hsource (SimplicialComplex.zV ab8 aJo)
  have ah0 : (g p : X) ∈ frontier R := by
    rw [← hHB ⟨p, hpA⟩]
    exact (HB ⟨p, hpA⟩).property
  rcases wD with hinterior | ⟨ell, v, hv, kF⟩
  · exact False.elim (ah0.2 (interior_maximal hinterior B.open_source hpB))
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  obtain ⟨a, r, hra, har, haz⟩ :=
    ell.toAffineMap.ccX (F := V2) hell (by simp)
  obtain ⟨q0, aWh, _, abR, _⟩ := B.ftk
    ell (B.aN7 ell hell kF) a r hra har haz (HB ⟨p, hpA⟩)
  let q := HB.toOpenPartialHomeomorph.trans q0
  refine ⟨r, q, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨mem_univ _, ?_⟩
    change HB z ∈ q0.source
    rw [aWh]
    change (HB z : X) ∈ B.source
    rw [hHB]
    exact hsource (SimplicialComplex.zV ab8 hz)
  · intro z
    change q0 (HB z) = r (B (g z))
    rw [abR, hHB]
  · exact (show (A.jZ p).n9 (fun z => B (g z)) from
      fun s hs => n8 s (ab8 hs)).postcomp r
theorem qQx
    (K A : SimplicialComplex ℝ E) (hA : A.faces.Finite) (hAK : A ≤ K)
    {R : Set X} (g : E → R) (HB : A.space ≃ₜ frontier R)
    (hHB : ∀ z : A.space, (HB z : X) = (g z : X))
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) :
    ∀ p : E, {p} ∈ A.faces → ∃ f : E → V2,
      (A.ags {p}).n9 f ∧
      InjOn f (A.ags {p}).space ∧
      f p ∈ interior (f '' (A.ags {p}).space) := by
  intro p hp
  obtain ⟨B, hsource, n8, wD⟩ := ac6 p (hAK hp)
  obtain ⟨r, q, aWh, abR, aRd⟩ :=
    aayT K A hAK g HB hHB hp B hsource n8 wD
  let f : E → V2 := fun z => r (B (g z))
  have ab8 : A.ags {p} = A.jZ p :=
    A.bUL p
  refine ⟨f, ab8.symm ▸ aRd, ?_⟩
  exact A.qQy hA hp q f
    (fun z hz => aWh z (ab8 ▸ hz)) (fun z _ => abR z)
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
def a0O : (S × unitInterval) ≃ₜ (S × unitInterval) :=
  τ.prodCongr unitInterval.symmHomeomorph
include hτ in
theorem eai : Function.Involutive (a0O τ) := fun z =>
  Prod.ext (hτ z.1) (unitInterval.symm_symm z.2)
theorem qRf (hfree : ∀ x, τ x ≠ x) (z : S × unitInterval) : a0O τ z ≠ z :=
  fun h => hfree z.1 (congrArg Prod.fst h)
abbrev Model := bGY.Model (a0O τ) (eai τ hτ)
def projection : S × unitInterval → Model τ hτ :=
  bGY.projection (a0O τ) (eai τ hτ)
theorem clW (x y : S × unitInterval) :
    projection τ hτ x = projection τ hτ y ↔ x = y ∨ x = a0O τ y :=
  bGY.clW _ _ x y
theorem aaAH (x : S × unitInterval) :
    projection τ hτ (a0O τ x) = projection τ hτ x :=
  bGY.mHS _ _ x
theorem continuous_projection : Qi (projection τ hτ) :=
  bGY.continuous_projection _ _
theorem kdS [T2Space S] (hfree : ∀ x, τ x ≠ x) :
    IsCoveringMap (projection τ hτ) :=
  bGY.kdS _ _ (qRf τ hfree)
abbrev midpoint := mIh.midpoint
def aCm (x : S) : Model τ hτ := projection τ hτ (x, 0)
theorem mH5 [T2Space S] [PathConnectedSpace S]
    (hfree : ∀ x, τ x ≠ x) (R : ModuleCat.{u} (ZMod 2)) :
    ∃ (i : R ⟶ (TopCat.toSSet.obj (TopCat.of (Model τ hτ))).homology R 1)
      (r : (TopCat.toSSet.obj (TopCat.of (Model τ hτ))).homology R 1 ⟶ R),
      i ≫ r = 𝟙 R := by
  let x : S := Classical.arbitrary _
  let f : C(S, S × unitInterval) :=
    ⟨fun y => (y, midpoint), continuous_id.prodMk continuous_const⟩
  let P := (PathConnectedSpace.somePath x (τ x)).map f.continuous
  have he : a0O τ (x, midpoint) = f (τ x) :=
    Prod.ext rfl mIh.aaAG
  exact qQ1.mH5 (projection τ hτ) (a0O τ)
    (eai τ hτ) (qRf τ hfree) (clW τ hτ)
    (kdS τ hτ hfree) Quotient.mk_surjective R (x, midpoint)
    (P.cast rfl he)
end PoincareMT.aY.bUN
end
end
section
open Set
open scoped Topology
namespace PoincareMT.aY
theorem aamV
    {X κ : Type*} [Qd X] [Finite κ]
    {A : κ → Type*} [∀ i, Qd (A i)]
    (R Q : Set X) (O : κ → Set X)
    (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i, O i) (hcQ : IsClosed Q)
    (hCR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    ∃ e : ContinuousMap.HomotopyEquiv (b21 R W) Q,
      ∀ x : Q, ((e.invFun x).val : X) = x := by
  obtain ⟨F, hF0, hF1, hfix⟩ :=
    aamW R Q O W hQ hcQ hCR hdis hO
  have hQR : Q ⊆ R := hQ ▸ sdiff_subset
  let inc : C(Q, b21 R W) :=
    ⟨fun x => ⟨⟨x, hQR x.property⟩,
      aalT R O W hO ⟨x, hQR x.property⟩
        ((show (x : X) ∈ R \ ⋃ i, O i from hQ ▸ x.property).2)⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let r : C(b21 R W, Q) :=
    ⟨fun x => ⟨(F (1, x)).val, hF1 x⟩,
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (F.continuous.comp (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  have Hr : (ContinuousMap.id (b21 R W)).Homotopy (inc.comp r) :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := hF0
      map_one_left := fun x => rfl }
  have he : r.comp inc = ContinuousMap.id Q := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun y : b21 R W => (y.val : X))
      (hfix 1 (inc x) x.property)
  refine ⟨{ toFun := r
            invFun := inc
            left_inv := ⟨Hr.symm⟩
            right_inv := ?_ }, fun _ => rfl⟩
  rw [he]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
def efW := {t : unitInterval | (t : ℝ) ≠ 1 / 2}
noncomputable def ds2 (t : efW) : unitInterval :=
  if (t.val : ℝ) < 1 / 2 then 0 else 1
theorem aalw : Qi ds2 := by
  have hc : Qi (fun t : efW => (t.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have he : {t : efW | (t.val : ℝ) < 1 / 2}ᶜ =
      {t | (1 / 2 : ℝ) < t.val} := by
    ext t
    simp only [mem_compl_iff,mem_ofPred_eq,not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (Ne.symm t.property))
  have hcl : IsClopen {t : efW | (t.val : ℝ) < 1 / 2} :=
    ⟨isOpen_compl_iff.mp (he ▸ isOpen_lt continuous_const hc),
      isOpen_lt hc continuous_const⟩
  apply Continuous.if _ continuous_const continuous_const
  intro t ht
  rw [hcl.frontier_eq] at ht
  exact False.elim ht
noncomputable def ds3
    (s : unitInterval) (t : efW) : unitInterval :=
  ⟨(1 - (s : ℝ)) * t.val + (s : ℝ) * ds2 t, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.val.property.1)
        (mul_nonneg s.property.1 (ds2 t).property.1)
    · have h0 := t.val.property.2
      have h1 := (ds2 t).property.2
      nlinarith [s.property.1,s.property.2]⟩
theorem aalx :
    Qi (fun z : unitInterval × efW =>
      ds3 z.1 z.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (aalw.comp continuous_snd)))
theorem aaly (s : unitInterval) (t : efW) :
    (ds3 s t : ℝ) ≠ 1 / 2 := by
  rcases lt_or_gt_of_ne t.property with ht | ht
  · have he : ds2 t = 0 := if_pos ht
    apply ne_of_lt
    change (1 - (s : ℝ)) * t.val + (s : ℝ) * ds2 t < 1 / 2
    rw [he]
    change (1 - (s : ℝ)) * t.val + (s : ℝ) * 0 < 1 / 2
    nlinarith [s.property.1,t.val.property.1]
  · have he : ds2 t = 1 := if_neg (not_lt.mpr ht.le)
    apply ne_of_gt
    change (1 / 2 : ℝ) < (1 - (s : ℝ)) * t.val + (s : ℝ) * ds2 t
    rw [he]
    change (1 / 2 : ℝ) < (1 - (s : ℝ)) * t.val + (s : ℝ) * 1
    nlinarith [s.property.1,t.val.property.2]
@[simp] theorem aalz (t : efW) :
    ds3 0 t = t.val := by
  apply Subtype.ext
  simp [ds3]
@[simp] theorem aalA (t : efW) :
    ds3 1 t = ds2 t := by
  apply Subtype.ext
  simp [ds3]
theorem aalB (s : unitInterval) (t : efW)
    (ht : t.val = 0 ∨ t.val = 1) : ds3 s t = t.val := by
  rcases ht with ht | ht
  · have he : ds2 t = 0 := by simp [ds2,ht]
    apply Subtype.ext
    simp [ds3,ht,he]
  · have he : ds2 t = 1 := by norm_num [ds2,ht]
    apply Subtype.ext
    simp [ds3,ht,he]
theorem qLv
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
    ∃ F : C(unitInterval × (R \ ⋃ i, S i : Set X), (R \ ⋃ i, S i : Set X)),
      (∀ x, F (0,x) = x) ∧
      (∀ x, (F (1,x) : X) ∈ Q) ∧
      (∀ s (x : (R \ ⋃ i, S i : Set X)), (x : X) ∈ Q → F (s,x) = x) := by
  classical
  let U := R \ ⋃ i, S i
  let P : Option κ → Set (unitInterval × U) := fun j => match j with
    | none => {z | (z.2 : X) ∈ Q}
    | some i => {z | (z.2 : X) ∈ closure (O i)}
  let coord (i : κ) (z : P (some i)) : A i × unitInterval :=
    (W i).symm ⟨z.val.2,z.property⟩
  have hc (i : κ) : Qi (coord i) :=
    (W i).symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have ht (i : κ) (z : P (some i)) : ((coord i z).2 : ℝ) ≠ 1 / 2 := by
    intro ht
    have hi := (hS i (coord i z)).mpr ht
    have heq : (W i (coord i z) : X) = z.val.2 :=
      congrArg Subtype.val ((W i).apply_symm_apply _)
    rw [heq] at hi
    exact z.val.2.property.2 (mem_iUnion.mpr ⟨i,hi⟩)
  let tm (i : κ) (z : P (some i)) : efW := ⟨(coord i z).2,ht i z⟩
  have htm (i : κ) : Qi (tm i) := ((hc i).snd).subtype_mk _
  let H : ∀ j, C(P j,X) := fun j => match j with
    | none => ⟨fun z => z.val.2,
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)⟩
    | some i => ⟨fun z => W i ((coord i z).1,ds3 z.val.1 (tm i z)),
        continuous_subtype_val.comp ((W i).continuous.comp
          ((hc i).fst.prodMk (aalx.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk (htm i)))))⟩
  have hnot (i : κ) (x : closure (O i)) : (x : X) ∈ Q ↔ (x : X) ∉ O i := by
    rw [hQ]
    simp only [mem_sdiff,hCR i x.property,true_and]
    constructor
    · exact fun hx hi => hx (mem_iUnion.mpr ⟨i,hi⟩)
    · intro hx hf
      obtain ⟨j,hj⟩ := mem_iUnion.mp hf
      by_cases he : i = j
      · exact hx (he ▸ hj)
      · exact disjoint_left.mp (hdis he) x.property (subset_closure hj)
  have hfix (i : κ) (z : P (some i)) (hz : (z.val.2 : X) ∈ Q) :
      H (some i) z = z.val.2 := by
    have hn : ¬ ((0 : ℝ) < (coord i z).2 ∧ ((coord i z).2 : ℝ) < 1) := by
      rw [←hO i]
      simpa only [coord,Homeomorph.apply_symm_apply] using
        (hnot i ⟨z.val.2,z.property⟩).mp hz
    have he : (coord i z).2 = 0 ∨ (coord i z).2 = 1 := by
      by_cases hh : ((coord i z).2 : ℝ) = 0
      · exact Or.inl (Subtype.ext hh)
      · right
        apply Subtype.ext
        have hp : (0 : ℝ) < (coord i z).2 :=
          lt_of_le_of_ne (coord i z).2.property.1 (Ne.symm hh)
        exact le_antisymm (coord i z).2.property.2
          (not_lt.mp (fun hh => hn ⟨hp,hh⟩))
    change (W i ((coord i z).1,ds3 z.val.1 (tm i z)) : X) = _
    rw [aalB _ _ he]
    exact congrArg Subtype.val ((W i).apply_symm_apply _)
  have hagree : ∀ j k z (hj : z ∈ P j) (hk : z ∈ P k),
      H j ⟨z,hj⟩ = H k ⟨z,hk⟩ := by
    intro j k z hj hk
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some i => exact (hfix i ⟨z,hk⟩ hj).symm
    | some i =>
      cases k with
      | none => exact hfix i ⟨z,hj⟩ hk
      | some j =>
        by_cases he : i = j
        · subst j; rfl
        · exact False.elim (disjoint_left.mp (hdis he) hj hk)
  have hcover : ⋃ j, P j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    by_cases hz : (z.2 : X) ∈ Q
    · exact ⟨none,hz⟩
    · have hx : (z.2 : X) ∈ ⋃ i, O i := by
        by_contra hn
        exact hz (hQ ▸ ⟨z.2.property.1,hn⟩)
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨some i,subset_closure hi⟩
  let G := Set.liftCover P (fun j => H j) hagree hcover
  have hval (j : Option κ) (z : P j) : G z = H j z := Set.liftCover_coe z
  have hG : Qi G := by
    apply (locallyFinite_of_finite P).continuous hcover
    · intro j
      cases j with
      | none => exact hcQ.preimage (continuous_subtype_val.comp continuous_snd)
      | some i => exact isClosed_closure.preimage (continuous_subtype_val.comp continuous_snd)
    · intro j
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (P j).domRestrict G = H j := funext (hval j)
      rw [he]
      exact (H j).continuous
  have hGU (z : unitInterval × U) : G z ∈ U := by
    obtain ⟨j,hj⟩ := iUnion_eq_univ_iff.mp hcover z
    rw [hval j ⟨z,hj⟩]
    cases j with
    | none => exact z.2.property
    | some i =>
      refine ⟨hCR i (W i _).property,?_⟩
      intro hs
      obtain ⟨j,hj⟩ := mem_iUnion.mp hs
      by_cases hij : i = j
      · subst j
        exact aaly _ _ ((hS i _).mp hj)
      · exact disjoint_left.mp (hdis hij) (W i _).property (hSC j hj)
  let F : C(unitInterval × U,U) := ⟨fun z => ⟨G z,hGU z⟩,hG.subtype_mk _⟩
  refine ⟨F,?_,?_,?_⟩
  · intro x
    apply Subtype.ext
    obtain ⟨j,hj⟩ := iUnion_eq_univ_iff.mp hcover (0,x)
    change G (0,x) = (x : X)
    rw [hval j ⟨(0,x),hj⟩]
    cases j with
    | none => rfl
    | some i =>
      change (W i ((coord i ⟨(0,x),hj⟩).1,
        ds3 0 (tm i ⟨(0,x),hj⟩)) : X) = _
      rw [aalz]
      exact congrArg Subtype.val ((W i).apply_symm_apply _)
  · intro x
    obtain ⟨j,hj⟩ := iUnion_eq_univ_iff.mp hcover (1,x)
    change G (1,x) ∈ Q
    rw [hval j ⟨(1,x),hj⟩]
    cases j with
    | none => exact hj
    | some i =>
      apply (hnot i (W i _)).mpr
      rw [hO i]
      change ¬ ((0 : ℝ) < ds3 1 (tm i ⟨(1,x),hj⟩) ∧
        (ds3 1 (tm i ⟨(1,x),hj⟩) : ℝ) < 1)
      rw [aalA]
      unfold ds2
      split_ifs <;> norm_num
  · intro s x hx
    apply Subtype.ext
    exact hval none ⟨(s,x),hx⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E ι : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aaXy
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A B : ι → SimplicialComplex ℝ E)
    (hAK : ∀ i, A i ≤ K) (hBK : ∀ i, B i ≤ K)
    (hclosed : IsClosed (K.space \ ⋃ i, (A i).space \ (B i).space)) :
    ∃ L : SimplicialComplex ℝ E, L ≤ K ∧ L.faces.Finite ∧
      L.space = K.space \ ⋃ i, (A i).space \ (B i).space ∧
      ∀ J : SimplicialComplex ℝ E, J ≤ K →
        J.space ⊆ K.space \ ⋃ i, (A i).space \ (B i).space → J ≤ L := by
  let p := K.space \ ⋃ i, (A i).space \ (B i).space
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ p}
      indep := fun hs => K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hLK : L ≤ K := fun _ hs => hs.1
  have hLp : L.space ⊆ p := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  refine ⟨L, hLK, hK.subset hLK, hLp.antisymm ?_, ?_⟩
  · rintro x ⟨hxK, eCz⟩
    obtain ⟨s, hs, hxs⟩ := K.aYl hK hxK
    have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ p := by
      intro y hy
      refine ⟨K.convexHull_subset_space hs (intrinsicInterior_subset hy), ?_⟩
      intro aaXE
      obtain ⟨i, hyA, hyB⟩ := mem_iUnion.mp aaXE
      have hsA := K.bNj (A i) (hAK i) hs hy hyA
      have hxA := (A i).convexHull_subset_space hsA (intrinsicInterior_subset hxs)
      have hxB : x ∈ (B i).space := by
        by_contra hn
        exact eCz (mem_iUnion.mpr ⟨i, hxA, hn⟩)
      have hsB := K.bNj (B i) (hBK i) hs hxs hxB
      exact hyB ((B i).convexHull_subset_space hsB (intrinsicInterior_subset hy))
    have n8 : convexHull ℝ (s : Set E) ⊆ p :=
      (convex_convexHull ℝ (s : Set E)).e0X.trans
        (closure_minimal hrel hclosed)
    exact L.convexHull_subset_space ⟨hs, n8⟩ (intrinsicInterior_subset hxs)
  · intro J hJK hJp s hs
    exact ⟨hJK hs, (J.convexHull_subset_space hs).trans hJp⟩
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [Qh E] [Qa F] [Qb ℝ F]
theorem qPT
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) :
    ∀ s ∈ (K.aaB.jZ p).faces,
      ∃ t ∈ (K.jZ p).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  intro s hs
  obtain ⟨a, ha, hchain, rfl, hpa⟩ :=
    (K.gRB hp s).mp hs
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  refine ⟨m.val, ⟨m.property, ?_⟩, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  · simpa only [Finset.insert_eq_of_mem (hpa m hm)] using m.property
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have him : i.val ⊆ m.val := by
      rcases hchain i hi m hm with h | h
      · exact h
      · exact hmax hi h
    exact convexHull_mono him
      (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))
theorem mGX
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) :
    (K.aaB.jZ p).space ⊆ (K.jZ p).space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hst⟩ := K.qPT hp s hs
  exact (K.jZ p).convexHull_subset_space ht (hst hxs)
theorem aaxu [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) {f : E → F}
    (hf : (K.jZ p).n9 f)
    (hinj : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    f p ∈ interior (f '' (K.aaB.jZ p).space) := by
  have hK : K.faces.Finite := Set.toFinite _
  have hpbar := K.gRC hp
  obtain ⟨ε, hε, iJ⟩ := K.aaB.b3e
    K.buk hpbar
  let D := (K.jZ p).space ∩ (ball p ε)ᶜ
  have hD : Qf D :=
    ((K.jZ p).adC (bnr hK p)).inter_right
      isOpen_ball.isClosed_compl
  have hfD : IsClosed (f '' D) :=
    (hD.image_of_continuousOn ((hf.continuousOn (bnr hK p)).mono
      inter_subset_left)).isClosed
  have aJo : p ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    exact ⟨hp, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ K.faces from hp)⟩
  have hfpD : f p ∉ f '' D := by
    rintro ⟨x, hx, hxp⟩
    have he := hinj hx.1 aJo hxp
    exact hx.2 (he ▸ mem_ball_self hε)
  apply interior_maximal (t := interior (f '' (K.jZ p).space) \ f '' D)
    ?_ (isOpen_interior.inter hfD.isOpen_compl) ⟨hint, hfpD⟩
  rintro y ⟨hy, hyD⟩
  obtain ⟨x, hx, rfl⟩ := interior_subset hy
  refine ⟨x, iJ ⟨?_, ?_⟩, rfl⟩
  · rw [K.azA.aaN]
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact K.convexHull_subset_space hs.1 hxs
  · by_contra h
    exact hyD ⟨x, ⟨hx, h⟩, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Topology
namespace Set
theorem IsCompact.qP8
    {Y : Type*} [Qd Y] {D : Set Y} (hD : Qf D)
    {O : Set (Y × ℝ)} (hO : IsOpen O) (hzero : D ×ˢ {(0 : ℝ)} ⊆ O) :
    ∃ r : ℝ, 0 < r ∧ D ×ˢ Icc (-r) r ⊆ O := by
  obtain ⟨A, V, _, hV, hDA, h0V, hAV⟩ :=
    generalized_tube_lemma hD isCompact_singleton hO hzero
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton (0 : ℝ))))
  refine ⟨r, hr, ?_⟩
  intro x hx
  apply hAV
  refine ⟨hDA hx.1, hrV ?_⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le, mem_Icc] using hx.2
end Set
namespace OpenPartialHomeomorph
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qd X]
theorem aax2
    (B : Qc X E)
    (T : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E)
    {D : Set (ℝ × ℝ)} (hD : Qf D)
    {U : Set X} (hU : IsOpen U)
    (hzero : ∀ z ∈ D, T (z, 0) ∈ B.target ∧ B.symm (T (z, 0)) ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      MapsTo T (D ×ˢ Icc (-r) r) B.target ∧
      MapsTo (B.symm ∘ T) (D ×ˢ Icc (-r) r) U ∧
      ContinuousOn (B.symm ∘ T) (D ×ˢ Icc (-r) r) ∧
      InjOn (B.symm ∘ T) (D ×ˢ Icc (-r) r) ∧
      Qf ((B.symm ∘ T) '' (D ×ˢ Icc (-r) r)) ∧
      (∀ x ∈ D ×ˢ Icc (-r) r, T.symm (B (B.symm (T x))) = x) ∧
      ∀ x ∈ D ×ˢ Icc (-r) r,
        B.symm (T x) ∈ (B.symm ∘ T) '' (D ×ˢ {(0 : ℝ)}) ↔ x.2 = 0 := by
  let O : Set ((ℝ × ℝ) × ℝ) := T ⁻¹' (B '' (U ∩ B.source))
  have hO : IsOpen O :=
    (B.isOpen_image_of_subset_source (hU.inter B.open_source) inter_subset_right).preimage
      T.continuous
  have hDO : D ×ˢ {(0 : ℝ)} ⊆ O := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    obtain ⟨hzt, hzU⟩ := hzero z hz
    exact ⟨B.symm (T (z, 0)), ⟨hzU, B.map_target hzt⟩, B.right_inv hzt⟩
  obtain ⟨r, hr, hprod⟩ := hD.qP8 hO hDO
  have hT : MapsTo T (D ×ˢ Icc (-r) r) B.target := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hprod hx
    exact hyx ▸ B.mapsTo hy.2
  have hmap : MapsTo (B.symm ∘ T) (D ×ˢ Icc (-r) r) U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hprod hx
    change B.symm (T x) ∈ U
    rw [← hyx, B.left_inv hy.2]
    exact hy.1
  have hc : ContinuousOn (B.symm ∘ T) (D ×ˢ Icc (-r) r) :=
    B.symm.continuousOn.comp T.continuous.continuousOn hT
  have hi : InjOn (B.symm ∘ T) (D ×ˢ Icc (-r) r) := by
    intro x hx y hy hxy
    exact T.injective (B.symm.injOn (hT hx) (hT hy) hxy)
  have h0r : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  refine ⟨r, hr, hT, hmap, hc, hi, (hD.prod isCompact_Icc).image_of_continuousOn hc,
    ?_, ?_⟩
  · intro x hx
    rw [B.right_inv (hT hx), T.symm_apply_apply]
  · intro x hx
    constructor
    · rintro ⟨y, hy, heq⟩
      have hy0 : y.2 = 0 := mem_singleton_iff.mp hy.2
      have aax9 : y ∈ D ×ˢ Icc (-r) r := ⟨hy.1, hy0 ▸ h0r⟩
      have hyx : y = x := hi aax9 hx heq
      exact hyx ▸ hy0
    · intro hx0
      exact ⟨x, ⟨hx.1, hx0⟩, rfl⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
theorem aaxs
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {d q : Set E} (hd : c8 F d q) (hdK : d ⊆ K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ (R D A : SimplicialComplex ℝ E) (g : E → F),
      R.faces.Finite ∧ R.aqi K ∧ D ≤ R ∧ D.space = d ∧
      A ≤ R ∧ A.space = convexHull ℝ (s : Set E) ∧
      R.n9 g ∧ InjOn g D.space ∧
      ∀ x ∈ d \ q, g x ∈ interior (g '' D.space) := by
  classical
  obtain ⟨_, C, hC, _, _, H, hH, fq⟩ := hd
  obtain ⟨f, hf, anh⟩ := hH
  obtain ⟨g, hg, hgf, _, _⟩ := hf.ds8 K hK hdK
    isOpen_univ (subset_univ _)
  obtain ⟨T, hT, hTs, hgT⟩ := hg
  obtain ⟨N, hN, hNK, hNT⟩ := K.dgp T hK hT hTs.symm
  obtain ⟨B, hB, hBs, _⟩ := hf
  let A : SimplicialComplex ℝ E :=
    { faces := {u | u ∈ K.faces ∧ u ⊆ s}
      indep := fun hu => K.indep hu.1
      isRelLowerSet_faces := by
        intro u hu
        exact ⟨K.nonempty_of_mem_faces hu.1, fun v hv hne =>
          ⟨K.down_closed hu.1 hv hne, hv.trans hu.2⟩⟩
      inter_subset_convexHull := fun hu hv => K.inter_subset_convexHull hu.1 hv.1 }
  have hA : A.faces.Finite := hK.subset (fun _ hu => hu.1)
  have hAs : A.space = convexHull ℝ (s : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hx
      exact convexHull_mono hu.2 hxu
    · intro hx
      exact mem_space_iff.mpr ⟨s, ⟨hs, Finset.Subset.rfl⟩, hx⟩
  let pieces : Bool → SimplicialComplex ℝ E := fun b => if b then B else A
  have aiE (b : Bool) : (pieces b).faces.Finite := by
    cases b <;> assumption
  have aaxt (b : Bool) : (pieces b).space ⊆ N.space := by
    cases b
    · exact hAs.subset.trans ((K.convexHull_subset_space hs).trans hNK.aaN.symm.subset)
    · exact hBs.subset.trans (hdK.trans hNK.aaN.symm.subset)
  obtain ⟨R, L, hR, hRN, hL⟩ :=
    N.f6B hN pieces aiE aaxt
  have hDs : (L true).space = d := (hL true).2.trans hBs
  have hEs : (L false).space = convexHull ℝ (s : Set E) := (hL false).2.trans hAs
  have hrep (x : d) : g x = (H x : F) := (hgf x.property).trans (anh x).symm
  have himage : g '' (L true).space = C := by
    rw [hDs]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hrep ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hrep x).trans (congrArg Subtype.val hx)⟩
  refine ⟨R, L true, L false, g, hR, hRN.trans hNK, (hL true).1, hDs,
    (hL false).1, hEs, hRN.a50 (hNT.a50 hgT), ?_, ?_⟩
  · intro x hx y hy hxy
    have hxD := hDs.subset hx
    have hyD := hDs.subset hy
    rw [hrep ⟨x, hxD⟩, hrep ⟨y, hyD⟩] at hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext hxy))
  · intro x hx
    rw [himage, hrep ⟨x, hx.1⟩]
    by_contra hnot
    exact hx.2 ((fq ⟨x, hx.1⟩).mpr
      ⟨subset_closure (H ⟨x, hx.1⟩).property, hnot⟩)
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
open Classical in
private theorem aaxK
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (hs2 : s.card = 2) (A : E →ᵃ[ℝ] ℝ) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hpzero : A p = 0) (hne : ∃ v ∈ s, A v ≠ 0) :
    ∃ u v : E, u ≠ v ∧ s = {u, v} ∧ A u < 0 ∧ 0 < A v ∧
      p = A.aHA u v := by
  classical
  obtain ⟨u, v, huv, hsuv⟩ := Finset.card_eq_two.mp hs2
  obtain ⟨w, hw, hsum, hval⟩ :=
    (K.indep hs).e0Y hp
  have hwu := hw u (hsuv.symm ▸ Finset.mem_insert_self _ _)
  have hwv := hw v (hsuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hsum' : w u + w v = 1 := by simpa only [hsuv, Finset.sum_pair huv] using hsum
  have w8 : AffineMap.lineMap u v (w v) = p := by
    rw [AffineMap.lineMap_apply_module, show 1 - w v = w u by linarith]
    simpa only [hsuv, Finset.sum_pair huv] using hval
  have bqz : w u * A u + w v * A v = 0 := by
    have h := congrArg A w8
    rw [A.apply_lineMap, AffineMap.lineMap_apply_module,
      show 1 - w v = w u by linarith, hpzero] at h
    simpa only [smul_eq_mul] using h
  have hn : A u ≠ 0 ∨ A v ≠ 0 := by
    obtain ⟨z, hz, hzero⟩ := hne
    simp only [hsuv, Finset.mem_insert, Finset.mem_singleton] at hz
    exact hz.elim (fun h => Or.inl (h ▸ hzero)) (fun h => Or.inr (h ▸ hzero))
  have qPY : p ∈ affineSpan ℝ ({u, v} : Set E) := by
    rw [← Finset.coe_pair, ← hsuv]
    exact convexHull_subset_affineSpan _ (intrinsicInterior_subset hp)
  by_cases hu : A u < 0
  · have hv : 0 < A v := by
      by_contra h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hwv.le (le_of_not_gt h)
      have h1 := mul_neg_of_pos_of_neg hwu hu
      linarith
    exact ⟨u, v, huv, hsuv, hu, hv,
      A.eBm (hu.trans hv).ne qPY hpzero⟩
  · have hv : A v < 0 := by
      by_contra h
      have hu0 : 0 ≤ A u := le_of_not_gt hu
      have hv0 : 0 ≤ A v := le_of_not_gt h
      rcases hn with hn | hn
      · have h1 := mul_pos hwu (lt_of_le_of_ne hu0 (Ne.symm hn))
        have h0 := mul_nonneg hwv.le hv0
        linarith
      · have h1 := mul_pos hwv (lt_of_le_of_ne hv0 (Ne.symm hn))
        have h0 := mul_nonneg hwu.le hu0
        linarith
    have hu' : 0 < A u := by
      by_contra h
      have h0 := mul_nonpos_of_nonneg_of_nonpos hwu.le (le_of_not_gt h)
      have h1 := mul_neg_of_pos_of_neg hwv hv
      linarith
    refine ⟨v, u, huv.symm, hsuv.trans (Finset.pair_comm _ _), hv, hu', ?_⟩
    exact A.eBm (hv.trans hu').ne
      (by simpa only [pair_comm] using qPY) hpzero
theorem aaxL
    (K : SimplicialComplex ℝ E) {s a b : Finset E}
    (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (ha : a ∈ K.faces) (hb : b ∈ K.faces) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hsa : s ⊆ a) (hsb : s ⊆ b) (hab : a ≠ b)
    (A : E →ᵃ[ℝ] ℝ) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hpzero : A p = 0) (hne : ∃ v ∈ s, A v ≠ 0) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧
      convexHull ℝ (a : Set E) ∩ {x | A x = 0} = segment ℝ p u ∧
      convexHull ℝ (b : Set E) ∩ {x | A x = 0} = segment ℝ p v ∧
      segment ℝ p u ∩ segment ℝ p v = {p} := by
  classical
  obtain ⟨u, v, _, hsuv, hu, hv, mG2⟩ :=
    K.aaxK hs hs2 A hp hpzero hne
  have adi (t : Finset E) (ht : t ∈ K.faces) (ht3 : t.card = 3) (hst : s ⊆ t) :
      ∃ z : E, z ≠ p ∧ convexHull ℝ (t : Set E) ∩ {x | A x = 0} = segment ℝ p z := by
    obtain ⟨w, hws, hwt⟩ := Finset.exists_eq_insert_iff.mpr ⟨hst, by omega⟩
    have efu : w ∉ affineSpan ℝ (s : Set E) := by
      intro hw
      have egk : w ∈ t := hwt ▸ Finset.mem_insert_self w s
      have himage : Subtype.val '' {x : t | (x : E) ∈ s} = (s : Set E) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hx
          exact ⟨⟨x, hst hx⟩, hx, rfl⟩
      exact hws ((K.indep ht).mem_affineSpan_iff ⟨w, egk⟩
        {x : t | (x : E) ∈ s} |>.mp (himage.symm ▸ hw))
    rw [hsuv, Finset.coe_pair] at efu
    obtain ⟨z, hz, sO⟩ := A.qPP hu hv efu
    refine ⟨z, mG2.symm ▸ hz, ?_⟩
    rw [← hwt, Finset.coe_insert, hsuv, Finset.coe_pair, mG2]
    exact sO
  obtain ⟨z, hz, hza⟩ := adi a ha ha3 hsa
  obtain ⟨w, hw, hwb⟩ := adi b hb hb3 hsb
  have habs : a ∩ b = s := by
    have hle : (a ∩ b).card ≤ 2 := by
      by_contra hn
      have he : a ∩ b = a :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hab' : a ⊆ b := he ▸ Finset.inter_subset_right
      exact hab (Finset.eq_of_subset_of_card_le hab' (by omega))
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_inter hsa hsb) (by omega)).symm
  have u6 : convexHull ℝ (s : Set E) ∩ {x | A x = 0} = {p} := by
    rw [hsuv, Finset.coe_pair, A.kdt hu hv, ← mG2]
  refine ⟨z, w, hz, hw, hza, hwb, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hya, hyb⟩
    have kbk := hza.symm.subset hya
    have qPZ := hwb.symm.subset hyb
    apply u6.subset
    refine ⟨?_, kbk.2⟩
    rw [← habs, Finset.coe_inter, ← K.convexHull_inter_convexHull ha hb]
    exact ⟨kbk.1, qPZ.1⟩
  · rintro y rfl
    exact ⟨left_mem_segment ℝ y z, left_mem_segment ℝ y w⟩
theorem aaxM
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) {s a b : Finset E}
    (hs : s ∈ K.faces) (hs2 : s.card = 2)
    (ha : a ∈ K.faces) (hb : b ∈ K.faces) (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hsa : s ⊆ a) (hsb : s ⊆ b) (hab : a ≠ b)
    (k9 : ∀ t ∈ K.faces, s ⊆ t → t ⊆ a ∨ t ⊆ b)
    (A : E →ᵃ[ℝ] ℝ) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hpzero : A p = 0) (hne : ∃ v ∈ s, A v ≠ 0) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧ segment ℝ p u ∩ segment ℝ p v = {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ K.space ∩ {y | A y = 0} ↔
        x ∈ segment ℝ p u ∪ segment ℝ p v := by
  obtain ⟨u, v, hu, hv, husa, hvsb, hinter⟩ :=
    K.aaxL hs hs2 ha hb ha3 hb3 hsa hsb hab A hp hpzero hne
  obtain ⟨U, hU, hpU, hlocal⟩ := K.dXP hK hs ha hb k9 hp
  refine ⟨u, v, hu, hv, hinter, ?_⟩
  filter_upwards [hU.mem_nhds hpU] with x hx
  rw [← husa, ← hvsb]
  have h := hlocal x hx
  simp only [mem_inter_iff, mem_union] at h ⊢
  tauto
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
theorem c8.aaRz
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {d r : Set E} (hd : c8 ℝ d r) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = d ∧
      ∀ s ∈ K.faces, s.card ≤ 2 := by
  classical
  obtain ⟨_, C, _, _, _, e, he, _⟩ := hd
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he.symm
  have himage : f '' C = d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e.symm ⟨x, hx⟩).property
    · intro x hx
      exact ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property, by rw [← hef, e.symm_apply_apply]⟩
  obtain ⟨K, hK, hKs, q7⟩ := hf.a9z hJ
  refine ⟨K, hK, hKs.trans (hJs ▸ himage), ?_⟩
  intro s hs
  obtain ⟨t, ht, _, hst⟩ := q7 s hs
  have hdim := (J.indep ht).card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  exact hst.trans (by simpa using hdim)
theorem mKn
    {E ι : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (d r : ι → Set E) (hd : ∀ i, c8 ℝ (d i) (r i)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ i, d i ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∀ s ∈ K.faces, ∃ i, convexHull ℝ (s : Set E) ⊆ d i := by
  classical
  choose J hJ hJs e1N using fun i => (hd i).aaRz
  obtain ⟨K, hK, hKs, q7⟩ := SimplicialComplex.bcW J hJ
  refine ⟨K, hK, by simpa only [hJs] using hKs, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, t, ht, hst⟩ := q7 s hs
    have hspan : (s : Set E) ⊆ affineSpan ℝ (t : Set E) :=
      (subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _))
    exact ((K.indep hs).card_le_card_of_subset_affineSpan hspan).trans (e1N i t ht)
  · intro s hs
    obtain ⟨i, t, ht, hst⟩ := q7 s hs
    exact ⟨i, hst.trans ((J i).convexHull_subset_space ht) |>.trans (hJs i).subset⟩
end Set
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E X V : Type*} [Qa E] [Qb ℝ E]
  [Qh E] [Qd X] [Qd V]
theorem gRz
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (B : Qc X V)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source) :
    InjOn (fun z => B (g z)) (K.jZ p).space ∧
      ∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ B.source ∧
        O ∩ R ⊆ (fun z => (g z : X)) '' (K.jZ p).space := by
  let S := (K.jZ p).space
  have hSK : S ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact K.convexHull_subset_space hs.1 hxs
  have hpK : p ∈ K.space := K.vertices_subset_space hp
  let pK : K.space := ⟨p, hpK⟩
  have ab8 : K.ags {p} = K.jZ p := by
    ext s
    simp only [ags, jZ, Finset.singleton_union]
  have hS : Subtype.val ⁻¹' S ∈ 𝓝 pK := by
    change Subtype.val ⁻¹' (K.jZ p).space ∈ 𝓝 pK
    rw [← ab8]
    exact K.dto hK hp pK (by
      simp [pK, intrinsicInterior_singleton])
  have hpS : p ∈ S := (show pK ∈ Subtype.val ⁻¹' S from mem_of_mem_nhds hS)
  have hgp : g p = H.symm pK := Subtype.ext (hg pK)
  have hHgp : H (g p) = pK := by rw [hgp, H.apply_symm_apply]
  have hT : H ⁻¹' (Subtype.val ⁻¹' S) ∈ 𝓝 (g p) := by
    have h := H.continuous.continuousAt.preimage_mem_nhds
      (show Subtype.val ⁻¹' S ∈ 𝓝 (H (g p)) by rw [hHgp]; exact hS)
    exact h
  obtain ⟨U, hU, hUT⟩ := (mem_nhds_subtype R (g p) _).mp hT
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.mp
    (inter_mem hU (B.open_source.mem_nhds (hsource hpS)))
  refine ⟨?_, O, hO, hpO, fun x hx => (hOU hx).2, ?_⟩
  · intro x hx y hy hxy
    have hxy' : (g x : X) = (g y : X) := B.injOn (hsource hx) (hsource hy) hxy
    have hgi : H.symm (⟨x, hSK hx⟩ : K.space) = H.symm ⟨y, hSK hy⟩ :=
      Subtype.ext ((hg ⟨x, hSK hx⟩).symm.trans (hxy'.trans (hg ⟨y, hSK hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hgi)
  · intro x hx
    let xR : R := ⟨x, hx.2⟩
    have hxS : (H xR : E) ∈ S := hUT (show xR ∈ Subtype.val ⁻¹' U from (hOU hx.1).1)
    refine ⟨H xR, hxS, ?_⟩
    exact (hg (H xR)).trans (congrArg Subtype.val (H.symm_apply_apply xR))
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X E ι : Type*} [Qd X]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  {R C : Set X}
theorem c4w
    (e : ι → Qc X (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (H : C ≃ₜ K.space) (F : X → E) (hCR : C ⊆ R) (x0 : R)
    (hHF : ∀ x : C, (H x : E) = F x)
    (abp : ∀ x ∈ C,
      ∃ (i : ι) (V : Set X) (a : E →ᴬ[ℝ] (Fin 3 → ℝ)),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) :
    ∃ f : E → R, ContinuousOn f K.space ∧
      (∀ z : K.space, (f z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (f z : X)) K.space := by
  classical
  let f : E → R := fun z => if hz : z ∈ K.space then
    ⟨H.symm ⟨z, hz⟩, hCR (H.symm ⟨z, hz⟩).property⟩ else x0
  have hval (z : E) (hz : z ∈ K.space) :
      (f z : X) = (H.symm ⟨z, hz⟩ : X) := by
    simp only [f, dif_pos hz]
  have hfc : ContinuousOn f K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcont : Qi (fun z : K.space =>
        (⟨H.symm z, hCR (H.symm z).property⟩ : R)) :=
      (continuous_subtype_val.comp H.symm.continuous).subtype_mk _
    apply hcont.congr
    intro z
    exact Subtype.ext (hval z z.property).symm
  have hfC : MapsTo (fun z => (f z : X)) K.space C := by
    intro z hz
    change (f z : X) ∈ C
    rw [hval z hz]
    exact (H.symm ⟨z, hz⟩).property
  have hFf : EqOn (F ∘ (fun z => (f z : X))) id K.space := by
    intro z hz
    change F (f z) = z
    rw [hval z hz]
    exact (hHF (H.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  refine ⟨f, hfc, fun z => hval z z.property, ?_⟩
  exact fuR e F C abp K hK
    (continuous_subtype_val.comp_continuousOn hfc) hfC
    ((K.wY (ContinuousAffineMap.id ℝ E)).afb hK) hFf
end PoincareMT.aY
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem achc
    {M E ι : Type*} [Qd M] [CompactSpace M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qc M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (p : ℝ) [Fact (0 < p)] (q : C(M, Qj p))
    (hloc : ∀ x : M, ∃ (i : ι) (K : SimplicialComplex ℝ E) (w : E → ℝ),
      K.faces.Finite ∧ x ∈ (e i).source ∧
      e i x ∈ interior K.space ∧ K.space ⊆ (e i).target ∧
      K.n9 w ∧
      ∀ z ∈ K.space, q ((e i).symm z) = (w z : Qj p)) :
    ∃ Z : Set (Qj p), Z.Finite ∧ ∀ c ∉ Z,
      ∀ x : M, q x = c →
        ∃ (a : ℝ) (ell : E →ᴬ[ℝ] ℝ) (v : E)
          (G : Qc M E),
          (a : Qj p) = c ∧ ell.contLinear v = 1 ∧
          x ∈ G.source ∧ ell (G x) = 0 ∧
          (∀ j, (e j).symm.trans G ∈ jz E) ∧
          (∀ y ∈ G.source, q y = ((ell (G y) + a : ℝ) : Qj p)) ∧
          ∀ y ∈ G.source, q y = c ↔ ell (G y) = 0 := by
  classical
  choose i K w hK hsource hxK _ hfK hlift using hloc
  let V : M → Set M := fun x =>
    (e (i x)).source ∩ (e (i x)) ⁻¹' interior (K x).space
  have hV (x : M) : IsOpen (V x) :=
    (e (i x)).continuousOn_toFun.isOpen_inter_preimage (e (i x)).open_source isOpen_interior
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hsource x, hxK x⟩)
  let Z : Set (Qj p) := ⋃ x ∈ s,
    (fun z => (w x z : Qj p)) '' (K x).vertices
  have hZ : Z.Finite := s.finite_toSet.biUnion fun x _ =>
    ((K x).asy (hK x)).image _
  refine ⟨Z, hZ, ?_⟩
  intro c hc x hxc
  obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hvalue : (w y (e (i y) x) : Qj p) = c := by
    have h := hlift y (e (i y) x) (interior_subset hxy.2)
    rw [(e (i y)).left_inv hxy.1, hxc] at h
    exact h.symm
  have hreg : ∀ z ∈ (K y).vertices, w y z ≠ w y (e (i y) x) := by
    intro z hz heq
    apply hc
    refine mem_iUnion₂.mpr ⟨y, hys, z, hz, ?_⟩
    change (w y z : Qj p) = c
    rw [heq]
    exact hvalue
  obtain ⟨a, ell, v, G, ha, hell, hxG, hzero, hG, hqG, oW⟩ :=
    achd e lV p q (i y) (K y)
      (hK y) (w y) (hfK y) hxy.1 hxy.2 (hlift y) hreg
  refine ⟨a, ell, v, G, ha.trans hxc, hell, hxG, hzero, hG, hqG, ?_⟩
  intro z hz
  simpa only [hxc] using oW z hz
end OpenPartialHomeomorph
namespace AddCircle
theorem nc2
    (p : ℝ) [Fact (0 < p)] {Z : Set (Qj p)} (hZ : Z.Finite)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ p) :
    ∃ t ∈ Ioo a b, (t : Qj p) ∉ Z := by
  have hinj : InjOn (fun t : ℝ => (t : Qj p)) (Ioo a b) := by
    intro x hx y hy hxy
    have hxI : x ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨ha.trans hx.1.le, by simpa only [zero_add] using hx.2.trans_le hb⟩
    have hyI : y ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨ha.trans hy.1.le, by simpa only [zero_add] using hy.2.trans_le hb⟩
    exact (coe_eq_coe_iff_of_mem_Ico hxI hyI).mp hxy
  obtain ⟨c, ⟨t, ht, rfl⟩, hc⟩ :=
    ((Ioo_infinite hab).image hinj).exists_notMem_finite hZ
  exact ⟨t, ht, hc⟩
theorem achf
    (p : ℝ) [Fact (0 < p)] {Z : Set (Qj p)} (hZ : Z.Finite) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (a : Qj p) ∉ Z ∧ (b : Qj p) ∉ Z ∧
      0 < a ∧ a < b ∧ b < p := by
  have hp : 0 < p := Fact.out
  obtain ⟨a, ha, haZ⟩ := nc2 p hZ
    (a := p / 4) (b := p / 3) (by linarith) (by linarith) (by linarith)
  obtain ⟨b, hb, hbZ⟩ := nc2 p hZ
    (a := 2 * p / 3) (b := 3 * p / 4) (by linarith) (by linarith) (by linarith)
  exact ⟨a, ha, b, hb, haZ, hbZ, by linarith [ha.1],
    by linarith [ha.2, hb.1], by linarith [hb.2]⟩
end AddCircle
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F ι κ : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E] [Qh E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  [Finite ι] [Finite κ]
theorem achF
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space)
    {S : Set E} (hS : IsClosed S)
    (N : ι → SimplicialComplex ℝ E) (hNK : ∀ i, (N i).space ⊆ K.space)
    (W : ι → Set K.space) (hW : ∀ i, IsOpen (W i))
    (hcover : ∀ x : K.space, (x : E) ∈ S → ∃ i, x ∈ W i)
    (hWN : ∀ i, Subtype.val '' W i ⊆ (N i).space)
    (f : ι → E → F) (hf : ∀ i, fF (f i) (N i).space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ t ∈ R.faces, (∀ v ∈ t, v ∈ (L a).vertices) → t ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, p ∈ S → ∃ i,
        (∀ x : K.space, (x : E) ∈ (R.jZ p).space → x ∈ W i) ∧
        (R.jZ p).space ⊆ (N i).space ∧
        (R.jZ p).n9 (f i) := by
  classical
  let N' : Option ι → SimplicialComplex ℝ E := fun i => i.elim K N
  let W' : Option ι → Set K.space := fun i =>
    i.elim (Subtype.val ⁻¹' Sᶜ) W
  let f' : Option ι → E → F := fun i => i.elim (fun _ => 0) f
  have hN' (i : Option ι) : (N' i).space ⊆ K.space := by
    cases i with
    | none => exact subset_rfl
    | some i => exact hNK i
  have hW' (i : Option ι) : IsOpen (W' i) := by
    cases i with
    | none => exact hS.isOpen_compl.preimage continuous_subtype_val
    | some i => exact hW i
  have asK (x : K.space) : ∃ i, x ∈ W' i := by
    by_cases hx : (x : E) ∈ S
    · obtain ⟨i, hi⟩ := hcover x hx
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  have hWN' (i : Option ι) : Subtype.val '' W' i ⊆ (N' i).space := by
    cases i with
    | none =>
        rintro _ ⟨x, _, rfl⟩
        exact x.property
    | some i => exact hWN i
  have hf' (i : Option ι) : fF (f' i) (N' i).space := by
    cases i with
    | none =>
        exact (K.wY
          (ContinuousAffineMap.const ℝ E (0 : F))).afb hK
    | some i => exact hf i
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    K.mHy hK J hJ hJK
      N' hN' W' hW' asK hWN' f' hf'
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpS
  have a7e : {p} ∈ R.faces := hp
  have aJo : p ∈ (R.jZ p).space := by
    apply (R.jZ p).convexHull_subset_space (s := {p})
    · exact ⟨a7e, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        using a7e⟩
    · simp
  have hpK : p ∈ K.space := hRK.aaN.subset (R.vertices_subset_space hp)
  obtain ⟨i, hiW, hiN, hif⟩ := ac6 p hp
  cases i with
  | none => exact False.elim ((hiW ⟨p, hpK⟩ aJo) hpS)
  | some i => exact ⟨i, hiW, hiN, hif⟩
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qb ℝ E]
  [Qh E] [Qd X]
theorem mLK
    (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3)
    (hu : psi.contLinear u = 1) (hv : ell.contLinear v = 1)
    (huv : psi.contLinear v = 0)
    (a : V2 →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] V2)
    (har : LeftInvOn a r {z | ell z = 0}) (haz : ∀ z, ell (a z) = 0) :
    ∃ w : V2, (psi.comp a).contLinear w = 1 := by
  let w := u - ell.contLinear u • v
  have hw : ell.contLinear w = 0 := by simp [w, map_sub, map_smul, hv]
  have hwp : psi.contLinear w = 1 := by simp [w, map_sub, map_smul, hu, huv]
  have hz : ell (w + a 0) = 0 := by
    have h := ell.toAffineMap.map_vadd (a 0) w
    change ell (w + a 0) = ell.contLinear w + ell (a 0) at h
    simpa only [hw, haz, add_zero] using h
  have hp : psi (w + a 0) - psi (a 0) = 1 := by
    have h := psi.toAffineMap.map_vadd (a 0) w
    change psi (w + a 0) = psi.contLinear w + psi (a 0) at h
    rw [h, hwp]
    ring
  refine ⟨r (w + a 0) - r (a 0), ?_⟩
  have h := (psi.comp a).toAffineMap.linearMap_vsub (r (w + a 0)) (r (a 0))
  change (psi.comp a).contLinear (r (w + a 0) - r (a 0)) =
    psi (a (r (w + a 0))) - psi (a (r (a 0))) at h
  rw [har hz, har (haz 0), hp] at h
  exact h
theorem gSS
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S : Set X} (H : K.space ≃ₜ S) (g : E → X)
    (hH : ∀ z : K.space, (H z : X) = g z)
    {p : E} (hp : p ∈ K.vertices) (T : Qc X V3)
    (hsource : MapsTo g (K.jZ p).space T.source)
    (n8 : (K.jZ p).n9 (fun z => T (g z)))
    (ell : V3 →ᴬ[ℝ] ℝ) (a : V2 →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] V2)
    (hra : Function.LeftInverse r a) (har : LeftInvOn a r {z | ell z = 0})
    (haz : ∀ z, ell (a z) = 0) (Q : Set V2)
    (hlocal : ∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ r (T y) ∈ Q) :
    let f : E → V2 := fun z => r (T (g z))
    (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
    ∃ V : Set V2, IsOpen V ∧ f p ∈ V ∧
      V ∩ Q ⊆ f '' (K.jZ p).space ∧ f '' (K.jZ p).space ⊆ Q := by
  classical
  let D : Set K.space := Subtype.val ⁻¹' (K.jZ p).space
  have hsub : (K.jZ p).space ⊆ K.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have hpK := K.vertices_subset_space hp
  let z : K.space := ⟨p, hpK⟩
  have hD : D ∈ 𝓝 z := by
    rw [show D = Subtype.val ⁻¹' (K.ags {p}).space from by
      rw [K.bUL]]
    exact K.dto hK hp z (by
      simp [z, intrinsicInterior_singleton])
  have aJo : p ∈ (K.jZ p).space := (show z ∈ D from mem_of_mem_nhds hD)
  have hgS (x : E) (hx : x ∈ K.space) : g x ∈ S := by
    rw [← hH ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hzero (x : E) (hx : x ∈ (K.jZ p).space) : ell (T (g x)) = 0 :=
    ((hlocal _ (hsource hx)).mp (hgS x (hsub hx))).1
  have hHD := H.isOpenMap.image_mem_nhds hD
  obtain ⟨W, hW, hWS⟩ := (mem_nhds_subtype S (H z) (H '' D)).mp hHD
  obtain ⟨O, hOW, hO, hpO⟩ := mem_nhds_iff.mp hW
  let V : Set V2 := a ⁻¹' (T '' (T.source ∩ O))
  refine ⟨n8.postcomp r, ?_, V, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hT : T (g x) = T (g y) := by
      rw [← har (hzero x hx), ← har (hzero y hy)]
      exact congrArg a hxy
    have hg := T.injOn (hsource hx) (hsource hy) hT
    have hHH : H ⟨x, hsub hx⟩ = H ⟨y, hsub hy⟩ := by
      apply Subtype.ext
      simpa only [hH] using hg
    exact congrArg Subtype.val (H.injective hHH)
  · exact (T.isOpen_image_source_inter hO).preimage a.continuous
  · change a (r (T (g p))) ∈ T '' (T.source ∩ O)
    rw [har (hzero p aJo)]
    exact ⟨g p, ⟨hsource aJo, by simpa only [hH] using hpO⟩, rfl⟩
  · intro w hw
    obtain ⟨y, ⟨hyT, hyO⟩, hya⟩ := hw.1
    have hyS : y ∈ S := (hlocal y hyT).mpr ⟨by rw [hya]; exact haz w, by
      rw [hya, hra]; exact hw.2⟩
    obtain ⟨x, hxD, hxH⟩ := hWS (show (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' W from hOW hyO)
    refine ⟨x, hxD, ?_⟩
    have hxy : g x = y := by
      rw [← hH x]
      exact congrArg Subtype.val hxH
    change r (T (g x)) = w
    rw [hxy, hya, hra]
  · rintro w ⟨x, hx, rfl⟩
    exact ((hlocal _ (hsource hx)).mp (hgS x (hsub hx))).2
theorem nbo
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S M : Set X} (H : K.space ≃ₜ S) (g : E → X)
    (hH : ∀ z : K.space, (H z : X) = g z)
    (hB : ∀ z ∈ K.space, g z ∈ M ↔ z ∈ B.space)
    (abp : ∀ p ∈ K.vertices, ∃ T : Qc X V3,
      MapsTo g (K.jZ p).space T.source ∧
      (K.jZ p).n9 (fun z => T (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ psi (T y) = 0)) :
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
    rw [har hz, ← hmark (g x) (hsource hx)]
    exact (hB x (hsub hx)).symm
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
theorem mLJ
    {M E G ι : Type*} [Qd M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
    (e : ι → Qc M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {F : M → G}
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    {S B : Set M} (hS : Qf S) (hinj : InjOn F S)
    (abp : ∀ x ∈ S, ∃ (T : Qc M E)
        (V : Set M) (cuts marks : Finset (E →ᵃ[ℝ] ℝ)),
      IsOpen V ∧ x ∈ V ∧ V ⊆ T.source ∧
      (∀ i, (e i).symm.trans T ∈ jz E) ∧
      (∀ y ∈ V, y ∈ S ↔ ∀ a ∈ cuts, a (T y) ≤ 0) ∧
      ∀ y ∈ V, y ∈ B ↔ ∀ a ∈ marks, a (T y) ≤ 0) :
    ∃ K L : SimplicialComplex ℝ G, K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' S ∧ L.space = F '' (S ∩ B) := by
  classical
  have hlocal (x : S) :
      ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
        IsOpen U ∧ (x : M) ∈ U ∧ D ⊆ S ∧ U ∩ S ⊆ D ∧
        K.faces.Finite ∧ L.faces.Finite ∧
        K.space = F '' D ∧ L.space = F '' (D ∩ B) := by
    obtain ⟨T, V, cuts, marks, hV, hxV, hVT, hT, hVS, hVB⟩ := abp x x.property
    exact abZf hinj T
      (OpenPartialHomeomorph.iNQ e hcover hF T hT)
      cuts marks hV hVT hVS hVB hxV
  choose U D K L hU hxU hDS hUD hK hL hKD hLD using hlocal
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have cft : (⋃ a : s, D a) = S := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
      exact hDS a hxa
    · intro x hx
      obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨a, has⟩, hUD a ⟨hxa, hx⟩⟩
  obtain ⟨K', hK', hKs, _⟩ :=
    SimplicialComplex.bcW (fun a : s => K a) (fun a => hK a)
  obtain ⟨L', hL', hLs, _⟩ :=
    SimplicialComplex.bcW (fun a : s => L a) (fun a => hL a)
  refine ⟨K', L', hK', hL', ?_, ?_⟩
  · rw [hKs]
    simp_rw [hKD]
    rw [← image_iUnion, cft]
  · rw [hLs]
    simp_rw [hLD]
    rw [← image_iUnion, ← iUnion_inter, cft]
end PoincareMT.aY.acr
end
section
open Set
namespace Geometry
variable {E F V M ι : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  [Qa V] [Qb ℝ V] [Qd M]
  {e : ι → Qc M V} {f : F → M} {S : Set F}
theorem e5.afH
    (hf : e5 e f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → F} (hg : fF g K.space)
    (hmap : MapsTo g K.space S) :
    e5 e (f ∘ g) K.space := by
  refine ⟨hf.continuousOn.comp hg.continuousOn hmap, ?_⟩
  intro x
  obtain ⟨i, J, V0, _, _, hV0, hgxV, hVJ, hfJ, aae⟩ :=
    hf.coordinates ⟨g x, hmap x.property⟩
  let gS : K.space → S := fun y => ⟨g y, hmap y.property⟩
  have hgS : Qi gS := hg.continuousOn.domRestrict.subtype_mk _
  let O : Set K.space := gS ⁻¹' V0
  have hO : IsOpen O := hV0.preimage hgS
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.a7f hK x hO hgxV
  have rua : MapsTo g N.space J.space := by
    intro y hy
    exact hVJ ⟨gS ⟨y, hNK hy⟩,
      hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy), rfl⟩
  exact ⟨i, N, W, hN, hNK, hW, hxW, hWN,
    fun y hy => hfJ (rua hy),
    aae.comp (hg.restrict N hN hNK) rua⟩
end Geometry
end
section
open Set Geometry
open scoped NNReal
namespace PoincareMT.aY
namespace bh9
local notation "E" => ((ℝ × ℝ) × ℝ)
noncomputable def bnL (r : ℝ) (p : E) : ℝ := max 0 (r - ‖p‖)
theorem nfl (r : ℝ) : LipschitzWith 1 (bnL r) := by
  have h : LipschitzWith 1 (fun p : E => r - ‖p‖) := by
    simpa using (LipschitzWith.const r).sub
      (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ))
  exact h.const_max 0
theorem actb (r : ℝ)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    fF (bnL r) K.space := by
  let x := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  let y := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  let z := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
  have hx := (K.wY x).afb hK
  have hy := (K.wY y).afb hK
  have hz := (K.wY z).afb hK
  have hnx := (K.wY (-x)).afb hK
  have hny := (K.wY (-y)).afb hK
  have hnz := (K.wY (-z)).afb hK
  have hn : fF (norm : E → ℝ) K.space := by
    apply (((hx.max hnx).max (hy.max hny)).max (hz.max hnz)).congr
    intro p _
    change max (max (max p.1.1 (-p.1.1)) (max p.1.2 (-p.1.2)))
      (max p.2 (-p.2)) = ‖p‖
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg]
  have hr := (K.wY (ContinuousAffineMap.const ℝ E r)).afb hK
  exact (hr.sub hn).cdm
theorem rAl (r c : ℝ) (hc : |c| < 1) :
    ∃ H : E ≃ₜ E,
      H.toOpenPartialHomeomorph ∈ jz E ∧
      (∀ p, H p = (p.1, p.2 + c * bnL r p)) ∧
      EqOn H id (Metric.closedBall (0 : E) r)ᶜ ∧
      (∀ p, (H p).1 = p.1) ∧
      (∀ p, (H.symm p).1 = p.1) := by
  let L : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  let u : E → E := fun p => (0, c * bnL r p)
  have hu : LipschitzWith L u := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro p q
    have hv : |bnL r p - bnL r q| ≤ ‖p - q‖ := by
      simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        (nfl r).norm_sub_le p q
    change ‖((0 : ℝ × ℝ) - 0, c * bnL r p - c * bnL r q)‖ ≤
      |c| * ‖p - q‖
    simp only [sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs, ← mul_sub, abs_mul]
    rw [max_eq_right (mul_nonneg (abs_nonneg c) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg c)
  obtain ⟨H, hH⟩ := hu.iY9 (show L < 1 from hc)
  have hval (p : E) : H p = (p.1, p.2 + c * bnL r p) := by
    rw [hH]
    exact Prod.ext (add_zero p.1) rfl
  have fO (p : E) : (H p).1 = p.1 := by rw [hval]
  refine ⟨H, ?_, hval, ?_, fO, ?_⟩
  · apply (amL H.toOpenPartialHomeomorph).mpr
    intro p _
    obtain ⟨K, hK, hpK, _⟩ :=
      SimplicialComplex.a3s
        isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ p))
    have hm := actb r K hK
    have apZ := hm.postcomp (c • ContinuousAffineMap.id ℝ ℝ)
    have hf := (K.wY
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).afb hK
    have hs := (K.wY
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).afb hK
    obtain ⟨J, hJ, hJK, hPL⟩ := hf.prod_mk (hs.add apZ)
    refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, ?_⟩
    · rw [hJK]
      exact hpK (mem_singleton p)
    · exact hPL.congr (fun q _ => (hval q).symm)
  · intro p hp
    have hnorm : r ≤ ‖p‖ := le_of_lt (by simpa using hp)
    rw [hval, bnL, max_eq_left (sub_nonpos.mpr hnorm), mul_zero, add_zero]
    rfl
  · intro p
    simpa only [H.apply_symm_apply] using (fO (H.symm p)).symm
theorem actc {r c : ℝ}
    (hc : |c| < 1) (hc0 : c ≠ 0) :
    ∃ H : E ≃ₜ E,
      H.toOpenPartialHomeomorph ∈ jz E ∧
      EqOn H id (Metric.closedBall (0 : E) r)ᶜ ∧
      (∀ p, (H p).1 = p.1) ∧
      (∀ p, (H.symm p).1 = p.1) ∧
      Disjoint (H '' {p : E | p.2 = 0})
        ({p : E | p.2 = 0} ∩ Metric.ball (0 : E) r) := by
  obtain ⟨H, hPL, hval, hoff, hfst, hinv⟩ := rAl r c hc
  refine ⟨H, hPL, hoff, hfst, hinv, disjoint_left.mpr ?_⟩
  rintro p ⟨q, hq, rfl⟩ ⟨hp, hball⟩
  have heq : H q = q := Prod.ext (hfst q) (hp.trans hq.symm)
  have hqr : ‖q‖ < r := by simpa only [heq, Metric.mem_ball, dist_zero_right] using hball
  have aby : 0 < bnL r q := lt_max_of_lt_right (sub_pos.mpr hqr)
  have hz : c * bnL r q = 0 := by
    have hq' : q.2 = 0 := hq
    have hp' : (H q).2 = 0 := hp
    have ht : (H q).2 = q.2 + c * bnL r q := by rw [hval]
    rw [hp', hq', zero_add] at ht
    exact ht.symm
  exact (mul_ne_zero hc0 (ne_of_gt aby)) hz
end bh9
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem fF.rvn
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : IsClosed C)
    {old f g : E → F}
    (hold : fF old K.space)
    (hf : fF f C) (hg : ContinuousOn g K.space)
    (aEK : EqOn g f (K.space ∩ C))
    (cpx : EqOn g old (K.space \ C)) :
    fF g K.space := by
  let e := (Module.finBasis ℝ F).equivFunL
  have aae : fF (e ∘ g) K.space :=
    fF.acfF K hK hC
      (hold.postcomp e.toContinuousLinearMap.toContinuousAffineMap)
      (hf.postcomp e.toContinuousLinearMap.toContinuousAffineMap)
      (e.continuous.comp_continuousOn hg)
      (fun x hx => congrArg e (aEK hx))
      (fun x hx => congrArg e (cpx hx))
  exact (aae.postcomp e.symm.toContinuousLinearMap.toContinuousAffineMap).congr
    (fun x _ => e.symm_apply_apply (g x))
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qh E]
    (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
include hlin in
omit [Qh E] in
private theorem gdH {s : Finset E} (hs : s ∈ K.faces) : (0 : E) ∉ s :=
  fun h => (hlin s hs).b8f (subset_convexHull ℝ _ h)
noncomputable def acbQ {n : ℕ} (hn : 0 < n) :
    K.acf (n + 1) ⊕ K.acf n ≃ (K.aNl hlin hinj).acf (n + 1) := by
  let f : K.acf (n + 1) ⊕ K.acf n →
      (K.aNl hlin hinj).acf (n + 1) := fun z => match z with
    | Sum.inl s => ⟨s.val, K.dhh hlin hinj s.property.1, s.property.2⟩
    | Sum.inr s => ⟨insert 0 s.val, ⟨Finset.insert_nonempty _ _, Or.inr (by
        rw [Finset.erase_insert (gdH K hlin s.property.1)]
        exact s.property.1)⟩, by
        rw [Finset.card_insert_of_notMem (gdH K hlin s.property.1), s.property.2]⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    have hval := congrArg Subtype.val hxy
    cases x with
    | inl s =>
      cases y with
      | inl t => exact congrArg Sum.inl (Subtype.ext hval)
      | inr t =>
        have hzero : (0 : E) ∈ s.val := hval.symm ▸ Finset.mem_insert_self 0 t.val
        exact (gdH K hlin s.property.1 hzero).elim
    | inr s =>
      cases y with
      | inl t =>
        have hzero : (0 : E) ∈ t.val := hval ▸ Finset.mem_insert_self 0 s.val
        exact (gdH K hlin t.property.1 hzero).elim
      | inr t =>
        apply congrArg Sum.inr
        apply Subtype.ext
        have he := congrArg (fun a : Finset E => a.erase 0) hval
        simpa only [f, Finset.erase_insert (gdH K hlin s.property.1),
          Finset.erase_insert (gdH K hlin t.property.1)] using he
  · intro s
    by_cases hs0 : (0 : E) ∈ s.val
    · have hcard : (s.val.erase 0).card = n := by
        rw [Finset.card_erase_of_mem hs0, s.property.2]
        omega
      have n8 : s.val.erase 0 ∈ K.faces := s.property.1.2.resolve_left (by
        intro he
        rw [he, Finset.card_empty] at hcard
        omega)
      refine ⟨Sum.inr ⟨s.val.erase 0, n8, hcard⟩, ?_⟩
      apply Subtype.ext
      exact Finset.insert_erase hs0
    · have n8 : s.val ∈ K.faces := by
        have h := s.property.1.2
        rw [Finset.erase_eq_of_notMem hs0] at h
        exact h.resolve_left s.property.1.1.ne_empty
      exact ⟨Sum.inl ⟨s.val, n8, s.property.2⟩, rfl⟩
theorem ruo {n : ℕ} (hn : 0 < n) (hK : K.faces.Finite) :
    Nat.card ((K.aNl hlin hinj).acf (n + 1)) =
      Nat.card (K.acf (n + 1)) + Nat.card (K.acf n) := by
  let : Finite (K.acf n) := K.bwK hK n
  let : Finite (K.acf (n + 1)) := K.bwK hK (n + 1)
  rw [← Nat.card_congr (K.acbQ hlin hinj hn), Nat.card_sum]
theorem acbR : (K.aNl hlin hinj).vertices = insert 0 K.vertices := by
  ext x
  by_cases hx : x = 0
  · subst x
    exact iff_of_true (K.dJm hlin hinj) (Or.inl rfl)
  · change (({x} : Finset E).Nonempty ∧ (({x} : Finset E).erase 0 = ∅ ∨
        ({x} : Finset E).erase 0 ∈ K.faces)) ↔ x = 0 ∨ {x} ∈ K.faces
    have hzero : (0 : E) ∉ ({x} : Finset E) := by simpa using Ne.symm hx
    simp [Finset.erase_eq_of_notMem hzero, hx]
theorem acbS (hK : K.faces.Finite) :
    Nat.card (K.aNl hlin hinj).vertices = Nat.card K.vertices + 1 := by
  change (K.aNl hlin hinj).vertices.ncard = K.vertices.ncard + 1
  rw [K.acbR hlin hinj]
  have hzero : (0 : E) ∉ K.vertices := fun h =>
    gdH K hlin h (Finset.mem_singleton_self 0)
  exact Set.ncard_insert_of_notMem hzero (K.asy hK)
theorem abdF (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    (K.aNl hlin hinj).aiu = 1 := by
  have bSz : IsEmpty (K.acf 3) := ⟨fun s => by
    have h := hdim s.val s.property.1
    omega⟩
  have h2 := congrArg (fun n : ℕ => (n : ℤ))
    (K.ruo hlin hinj (n := 1) (by omega) hK)
  have h3 := congrArg (fun n : ℕ => (n : ℤ))
    (K.ruo hlin hinj (n := 2) (by omega) hK)
  have h1 := congrArg (fun n : ℕ => (n : ℤ)) (K.acbS hlin hinj hK)
  norm_num at h1 h2 h3
  simp only [aiu, mXb] at h2 h3 ⊢
  simp only [Nat.card_coe_set_eq] at h1 h2 h3 ⊢
  omega
end Geometry.SimplicialComplex
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
theorem rf8
    (K : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 2)
    (hK : K.faces.Finite) [ContractibleSpace K.space] :
    K.aiu = 1 := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hcount := K.lJ.mW3
    (K.bns hK hconn) K.q0W
  rw [K.acbz hdim hK] at hcount
  simp only [finrank_bot, add_zero] at hcount
  rw [K.dut]
  omega
end Geometry.SimplicialComplex
end
section
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem rfZ
    (K C₀ C₁ C₂ C₃ U₀₁ U₂₃ W : SimplicialComplex ℝ E)
    (hC₀ : C₀.faces.Finite) (hC₁ : C₁.faces.Finite)
    (hC₂ : C₂.faces.Finite) (hC₃ : C₃.faces.Finite)
    (e4b : U₀₁.faces = C₀.faces ∪ C₁.faces)
    (hU₂₃ : U₂₃.faces = C₂.faces ∪ C₃.faces)
    (hK : K.faces = U₀₁.faces ∪ U₂₃.faces)
    (hW : W.faces = (C₀ ⊓ C₃).faces ∪ (C₁ ⊓ C₂).faces)
    (afAO : C₀.aiu = 1)
    (afAP : C₁.aiu = 1)
    (afAQ : C₂.aiu = 1)
    (afAR : C₃.aiu = 1)
    (h₀₁ : (C₀ ⊓ C₁).aiu = 1)
    (h₂₃ : (C₂ ⊓ C₃).aiu = 1)
    (h₀₃ : (C₀ ⊓ C₃).aiu = 1)
    (h₁₂ : (C₁ ⊓ C₂).aiu = 1)
    (kqC : (C₀ ⊓ C₂).faces = ∅)
    (nbV : (C₁ ⊓ C₃).faces = ∅)
    (nbW : ((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).faces = ∅) :
    K.aiu = 0 := by
  have acbD : U₀₁.faces.Finite := e4b ▸ hC₀.union hC₁
  have acbE : U₂₃.faces.Finite := hU₂₃ ▸ hC₂.union hC₃
  have hI₀₁ : U₀₁.aiu + (C₀ ⊓ C₁).aiu =
      C₀.aiu + C₁.aiu :=
    dgO C₀ C₁ U₀₁ hC₀ hC₁ e4b
  have hI₂₃ : U₂₃.aiu + (C₂ ⊓ C₃).aiu =
      C₂.aiu + C₃.aiu :=
    dgO C₂ C₃ U₂₃ hC₂ hC₃ hU₂₃
  have acbF : U₀₁.aiu = 1 := by
    omega
  have acbG : U₂₃.aiu = 1 := by
    omega
  have hWc : W.aiu = 2 := by
    have lrc := dgO
      (C₀ ⊓ C₃) (C₁ ⊓ C₂) W
      (hC₀.subset inf_le_left) (hC₁.subset inf_le_left) hW
    have bSz : ((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).aiu = 0 := by
      unfold aiu
      have n8 (n : ℕ) : IsEmpty (((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).acf n) := by
        exact ⟨fun s => by
          have hs : (s.1 : Finset E) ∈ ((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).faces := s.2.1
          have hs' : (s.1 : Finset E) ∈ (∅ : Set (Finset E)) := nbW ▸ hs
          exact hs'⟩
      letI := n8 1
      have h1 : Nat.card (((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).acf 1) = 0 := Nat.card_of_isEmpty
      letI := n8 2
      have h2 : Nat.card (((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).acf 2) = 0 := Nat.card_of_isEmpty
      letI := n8 3
      have h3 : Nat.card (((C₀ ⊓ C₃) ⊓ (C₁ ⊓ C₂)).acf 3) = 0 := Nat.card_of_isEmpty
      simp only [h1, h2, h3, Nat.cast_zero, sub_self, add_zero]
    omega
  have mD : (U₀₁ ⊓ U₂₃).faces = W.faces := by
    rw [hW]
    ext s
    change ((s ∈ U₀₁.faces ∧ s ∈ U₂₃.faces) ↔ _)
    rw [e4b, hU₂₃]
    change ((s ∈ C₀.faces ∨ s ∈ C₁.faces) ∧
      (s ∈ C₂.faces ∨ s ∈ C₃.faces)) ↔
      ((s ∈ C₀.faces ∧ s ∈ C₃.faces) ∨
        (s ∈ C₁.faces ∧ s ∈ C₂.faces))
    constructor
    · rintro ⟨hleft, hright⟩
      rcases hleft with hleft | hleft <;> rcases hright with hright | hright
      · have hs : s ∈ (C₀ ⊓ C₂).faces := ⟨hleft, hright⟩
        rw [kqC] at hs
        exact hs.elim
      · exact Or.inl ⟨hleft, hright⟩
      · exact Or.inr ⟨hleft, hright⟩
      · have hs : s ∈ (C₁ ⊓ C₃).faces := ⟨hleft, hright⟩
        rw [nbV] at hs
        exact hs.elim
    · intro hs
      rcases hs with hs | hs
      · exact ⟨Or.inl hs.1, Or.inr hs.2⟩
      · exact ⟨Or.inr hs.1, Or.inl hs.2⟩
  have gYA := dgO U₀₁ U₂₃ K acbD acbE hK
  have acbH : (U₀₁ ⊓ U₂₃).aiu = W.aiu := by
    have n8 (n : ℕ) : (U₀₁ ⊓ U₂₃).acf n = W.acf n :=
      congrArg (fun f : Set (Finset E) => {s // s ∈ f ∧ s.card = n}) mD
    unfold aiu
    rw [n8 1, n8 2, n8 3]
  rw [acbH, acbF, acbG, hWc] at gYA
  omega
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
def iP9 (s : Finset E) : ℤ :=
  (if s.card = 1 then 1 else 0) - (if s.card = 2 then 1 else 0) +
    (if s.card = 3 then 1 else 0)
theorem gS8 (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    K.aiu = ∑ s ∈ hK.toFinset, iP9 s := by
  classical
  have hcard (n : ℕ) : Nat.card (K.acf n) =
      (hK.toFinset.filter (fun s => s.card = n)).card :=
    Nat.subtype_card _ (by intro s; simp)
  simp only [aiu, hcard, iP9,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_boole]
variable {ι : Type*}
theorem ruq (C : ι → SimplicialComplex ℝ E)
    (S : Finset ι) (hne : S.Nonempty) :
    (S.inf' hne C).faces = ⋂ i ∈ S, (C i).faces := by
  ext s
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i S hi hS ih =>
    rw [Finset.inf'_cons hS]
    change (s ∈ (C i).faces ∧ s ∈ (S.inf' hS C).faces) ↔ _
    rw [ih]
    simp
theorem rur
    (C : ι → SimplicialComplex ℝ E) (hC : ∀ i, (C i).faces.Finite)
    (S : Finset ι) (U : SimplicialComplex ℝ E)
    (hU : U.faces = ⋃ i ∈ S, (C i).faces) :
    U.aiu =
      ∑ T : S.powerset.filter (·.Nonempty), (-1 : ℤ) ^ (T.val.card + 1) *
        (T.val.inf' (Finset.mem_filter.mp T.property).2 C).aiu := by
  classical
  have hUf : U.faces.Finite := hU ▸ S.finite_toSet.biUnion (fun i _ => hC i)
  have hfinset : hUf.toFinset = S.biUnion (fun i => (hC i).toFinset) := by
    ext s
    simp [hU]
  rw [U.gS8 hUf, hfinset, Finset.inclusion_exclusion_sum_biUnion]
  apply Finset.sum_congr rfl
  intro T _
  let hT := (Finset.mem_filter.mp T.property).2
  have hTf : (T.val.inf' hT C).faces.Finite := by
    obtain ⟨i, hi⟩ := hT
    exact (hC i).subset (Finset.inf'_le C hi)
  have bO7 : hTf.toFinset = T.val.inf' hT (fun i => (hC i).toFinset) := by
    ext s
    simp only [Set.Finite.mem_toFinset, ruq, mem_iInter]
    rw [Finset.mem_inf']
    simp
  rw [(T.val.inf' hT C).gS8 hTf, bO7]
  rfl
end Geometry.SimplicialComplex
end
section
open Set Geometry ContinuousLinearMap
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem abTc (u : E) (Q : E →L[ℝ] ℝ) :
    Function.RightInverse (toSpanSingleton ℝ u) Q ↔ Q u = 1 := by
  constructor
  · intro h
    simpa only [toSpanSingleton_apply_one] using h 1
  · intro h r
    change Q (r • u) = r
    rw [map_smul, h, smul_eq_mul, mul_one]
theorem abTd (u v : E) :
    Convex ℝ {Q : E →L[ℝ] ℝ | Q u = 1 ∧ Q v < 0} := by
  intro Q hQ R hR a b ha hb hab
  constructor
  · change a * Q u + b * R u = 1
    rw [hQ.1, hR.1, mul_one, mul_one, hab]
  · change a * Q v + b * R v < 0
    exact convex_Iio (0 : ℝ) hQ.2 hR.2 ha hb hab
noncomputable def abTe (u v : E)
    (hv : LinearIndependent ℝ ![u, v]) :
    cjp (toSpanSingleton ℝ u) (gXA u v) ≃ₜ
      {Q : E →L[ℝ] ℝ // Q u = 1 ∧ Q v < 0} :=
  Homeomorph.setCongr (by
    ext Q
    change (Function.RightInverse (toSpanSingleton ℝ u) Q ∧ InjOn Q (gXA u v)) ↔ _
    rw [abTc]
    exact and_congr_right (fun hu => abTf u v hv Q hu))
end PoincareMT.aY.Smoothing
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem abTg (u v : E) (hv : LinearIndependent ℝ ![u, v]) :
    ({Q : E →L[ℝ] ℝ | Q u = 1 ∧ Q v < 0} : Set (E →L[ℝ] ℝ)).Nonempty := by
  let V := Submodule.span ℝ (range ![u, v])
  let b : Module.Basis (Fin 2) ℝ V := Module.Basis.span hv
  let A : V →L[ℝ] ℝ := (b.coord 0 - b.coord 1).toContinuousLinearMap
  let Q : E →L[ℝ] ℝ := A.comp V.orthogonalProjectionOnto
  have hzero : (b 0 : E) = u := Module.Basis.coe_span_apply hv 0
  have hone : (b 1 : E) = v := Module.Basis.coe_span_apply hv 1
  refine ⟨Q, ?_, ?_⟩
  · rw [← hzero]
    simp [Q, A, Module.Basis.coord_apply]
  · rw [← hone]
    simp [Q, A, Module.Basis.coord_apply]
theorem abTh (u v : E)
    (hv : LinearIndependent ℝ ![u, v]) :
    ContractibleSpace (cjp (toSpanSingleton ℝ u) (gXA u v)) := by
  let : ContractibleSpace {Q : E →L[ℝ] ℝ // Q u = 1 ∧ Q v < 0} :=
    (abTd u v).contractibleSpace (abTg u v hv)
  exact (abTe u v hv).contractibleSpace
end PoincareMT.aY.Smoothing
end
section
open Set
namespace PoincareMT.aY.afP
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
private theorem abGi
    (a : (E × ℝ) →ₗ[ℝ] (E × ℝ)) (b : E →ₗ[ℝ] E)
    (adH : ∀ x : E, a (x, 0) = (b x, 0)) :
    LinearMap.det a = LinearMap.det b * (a (0, 1)).2 := by
  classical
  let v := Module.finBasis ℝ E
  let r := Module.Basis.singleton Unit ℝ
  let c := v.prod r
  let U : Matrix (Fin (Module.finrank ℝ E)) Unit ℝ :=
    fun i _ => v.repr (a (0, 1)).1 i
  let D : Matrix Unit Unit ℝ := fun _ _ => (a (0, 1)).2
  have hm : LinearMap.toMatrix c c a =
      Matrix.fromBlocks (LinearMap.toMatrix v v b) U 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [c, r, U, D, LinearMap.toMatrix_apply, Module.Basis.prod_apply, adH,
        Matrix.fromBlocks]
  rw [← LinearMap.det_toMatrix c a, hm, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix]
  rw [Matrix.det_unique D]
omit [FiniteDimensional ℝ E] in
private def riE (P : E →ᵃ[ℝ] (E × ℝ)) (v : E × ℝ) :
    (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
  P.linear.comp (LinearMap.fst ℝ E ℝ) + (LinearMap.snd ℝ E ℝ).smulRight v
noncomputable def dhI (P : E →ᵃ[ℝ] (E × ℝ)) (w : E × ℝ) : ℝ :=
  LinearMap.det (riE P (w - P 0))
theorem abFS
    (P : E →ᵃ[ℝ] (E × ℝ)) (A : (E × ℝ) ≃ᵃ[ℝ] (E × ℝ)) (B : E ≃ᵃ[ℝ] E)
    (adH : ∀ x : E, A (x, 0) = P (B x)) (w : E × ℝ) :
    dhI P w = LinearMap.det (A.linear : (E × ℝ) →ₗ[ℝ] (E × ℝ)) *
      (LinearMap.det (B.linear.symm : E →ₗ[ℝ] E) * (A.symm w).2) := by
  have hcomp (x : E) : A.linear (x, 0) = P.linear (B.linear x) := by
    calc
      A.linear (x, 0) = A (x, 0) - A (0, 0) := by
        have h := A.map_vadd (0, 0) (x, 0)
        change A ((x, 0) + 0) = A.linear (x, 0) + A (0, 0) at h
        rw [add_zero] at h
        exact (sub_eq_of_eq_add h).symm
      _ = P (B x) - P (B 0) := by rw [adH, adH]
      _ = P.linear (B x - B 0) := (P.linearMap_vsub (B x) (B 0)).symm
      _ = P.linear (B.linear x) := by
        have h := B.map_vadd 0 x
        change B (x + 0) = B.linear x + B 0 at h
        rw [add_zero] at h
        exact congrArg P.linear (sub_eq_of_eq_add h)
  have aj7 (x : E) : P.linear x = A.linear (B.linear.symm x, 0) := by
    simpa only [B.linear.apply_symm_apply] using (hcomp (B.linear.symm x)).symm
  let p0 : E × ℝ := (B.symm 0, 0)
  have hp0 : P 0 = A p0 := by
    simpa only [p0, B.apply_symm_apply] using (adH (B.symm 0)).symm
  let v := A.symm w - p0
  let j : E →ₗ[ℝ] (E × ℝ) :=
    (LinearMap.inl ℝ E ℝ).comp (B.linear.symm : E →ₗ[ℝ] E)
  let C : (E × ℝ) →ₗ[ℝ] (E × ℝ) :=
    j.comp (LinearMap.fst ℝ E ℝ) + (LinearMap.snd ℝ E ℝ).smulRight v
  have hv : A.linear v = w - P 0 := by
    calc
      A.linear v = w - A p0 := by
        have h := A.map_vadd p0 v
        change A (v + p0) = A.linear v + A p0 at h
        rw [show v + p0 = A.symm w by exact sub_add_cancel _ _,
          A.apply_symm_apply] at h
        exact (sub_eq_of_eq_add h).symm
      _ = w - P 0 := by rw [← hp0]
  have abGj (x : E) : C (x, 0) = (B.linear.symm x, 0) := by
    simp [C, j]
  have abGk : (C (0, 1)).2 = (A.symm w).2 := by
    simp [C, j, v, p0]
  have xg : riE P (w - P 0) =
      (A.linear : (E × ℝ) →ₗ[ℝ] (E × ℝ)).comp C := by
    apply LinearMap.ext
    intro p
    change P.linear p.1 + p.2 • (w - P 0) =
      A.linear ((B.linear.symm p.1, 0) + p.2 • v)
    rw [map_add, map_smul, ← aj7, hv]
  rw [dhI, xg, LinearMap.det_comp,
    abGi C (B.linear.symm : E →ₗ[ℝ] E) abGj, abGk]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qh E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.rhQ
    (T : aqk R D b)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 3) :
    ∃ P : V2 →ᴬ[ℝ] E, Function.Injective P ∧
      (∀ x ∈ convexHull ℝ (s : Set E), P (T.inverse x) = x) ∧
      P '' convexHull ℝ (T.inverse '' (s : Set E)) = convexHull ℝ (s : Set E) ∧
      ∀ x ∈ convexHull ℝ (T.inverse '' (s : Set E)), T.inverse (P x) = x := by
  classical
  have hD (x : E) (hx : x ∈ T.disk.space) : x ∈ D := T.beI.subset hx
  have hinj : InjOn T.inverse T.disk.space := by
    intro x hx y hy hxy
    have h : b.symm ⟨x, hD x hx⟩ = b.symm ⟨y, hD y hy⟩ := by
      apply Subtype.ext
      exact (T.inverse_eq ⟨x, hD x hx⟩).symm.trans
        (hxy.trans (T.inverse_eq ⟨y, hD y hy⟩))
    exact congrArg Subtype.val (b.symm.injective h)
  let f : V2 → E := fun x => if hx : x ∈ Cube then (b ⟨x, hx⟩ : E) else 0
  have hleft : LeftInvOn f T.inverse T.disk.space := by
    intro x hx
    rw [T.inverse_eq ⟨x, hD x hx⟩]
    simp only [f, dif_pos (b.symm ⟨x, hD x hx⟩).property, b.apply_symm_apply]
  have hright (x : V2) (hx : x ∈ Cube) : T.inverse (f x) = x := by
    rw [show f x = (b ⟨x, hx⟩ : E) from dif_pos hx, T.inverse_eq]
    exact congrArg Subtype.val (b.symm_apply_apply ⟨x, hx⟩)
  let L := T.bzs.afc hinj
  have bQL : L.space = Cube := by
    rw [T.bzs.akX]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [T.inverse_eq ⟨x, hD x hx⟩]
      exact (b.symm ⟨x, hD x hx⟩).property
    · intro x hx
      refine ⟨b ⟨x, hx⟩, T.beI.symm.subset (b ⟨x, hx⟩).property, ?_⟩
      exact (T.inverse_eq (b ⟨x, hx⟩)).trans
        (congrArg Subtype.val (b.symm_apply_apply ⟨x, hx⟩))
  have hf : L.n9 f := T.bzs.iYx hinj hleft
  let t : Finset V2 := s.image T.inverse
  have ht : t ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨s, hs, rfl⟩
  have htcard : t.card = Module.finrank ℝ V2 + 1 := by
    have hsi : InjOn T.inverse (s : Set E) := hinj.mono (T.disk.subset_space hs)
    have hct : t.card = s.card := Finset.card_image_iff.mpr hsi
    simpa [hcard] using hct
  have c4D : (t : Set V2) = T.inverse '' (s : Set E) := Finset.coe_image
  obtain ⟨P, hP⟩ := hf t ht
  have hPs (x : E) (hx : x ∈ convexHull ℝ (s : Set E)) : P (T.inverse x) = x := by
    have hxi : T.inverse x ∈ convexHull ℝ (t : Set V2) := by
      rw [c4D, ← T.bzs.image_convexHull hs]
      exact mem_image_of_mem T.inverse hx
    exact (hP hxi).symm.trans (hleft (T.disk.convexHull_subset_space hs hx))
  have hPr (x : V2) (hx : x ∈ convexHull ℝ (t : Set V2)) : T.inverse (P x) = x := by
    rw [← hP hx]
    exact hright x (bQL.subset (L.convexHull_subset_space ht hx))
  have hPi : InjOn P.toAffineMap (convexHull ℝ (t : Set V2)) := by
    intro x hx y hy hxy
    exact (hPr x hx).symm.trans ((congrArg T.inverse hxy).trans (hPr y hy))
  have hspan : affineSpan ℝ (convexHull ℝ (t : Set V2)) = ⊤ := by
    rw [affineSpan_convexHull]
    simpa using ((L.indep ht).bY5 htcard).tot
  have bOZ : Function.Injective P := by
    have hi := P.toAffineMap.bYI
      (convex_convexHull ℝ _)
      (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces ht)).convexHull hPi
    rw [hspan] at hi
    intro x y hxy
    exact hi (by trivial) (by trivial) hxy
  refine ⟨P, bOZ, hPs, ?_, ?_⟩
  · rw [← T.bzs.image_convexHull hs]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hPs x hx]
      exact hx
    · intro hy
      exact ⟨T.inverse y, mem_image_of_mem T.inverse hy, hPs y hy⟩
  · intro x hx
    exact hPr x (c4D.symm ▸ hx)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qb ℝ E]
structure bRe (R : Set E) {D : Set E} (b : D2 ≃ₜ D) where
  map : (V2 × ℝ) → E
  afd : fF map (D2 ×ˢ I)
  injective : InjOn map (D2 ×ˢ I)
  inside : MapsTo map (D2 ×ˢ I) R
  proper : ∀ x ∈ D2 ×ˢ I, map x ∈ frontier R ↔ x.1 ∈ Q2
  central : ∀ x : D2, map ((x : V2), 0) = b x
end PoincareMT.aY.afP
end
section
universe u v
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X : Type u} [Qd X] {ι : Type v}
structure j3 (e : ι → Qc X V3) (R : Set X) : Prop where
  cover : ∀ x : X, ∃ i, x ∈ (e i).source
  compatible : ∀ i j, (e i).symm.trans (e j) ∈ jz V3
  closed : IsClosed R
  halfspace : ∀ x ∈ frontier R,
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qc X V3),
      ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)
structure oG (e : ι → Qc X V3) (S : Set X) where
  parametrization : sphere (0 : V3) 1 ≃ₜ S
  map : V3 → X
  map_eq : ∀ x : sphere (0 : V3) 1, map x = (parametrization x : X)
  afd : e5 e map (sphere (0 : V3) 1)
structure adW (e : ι → Qc X V3) (D S : Set X) where
  aoY : S ⊆ D
  parametrization : closedBall (0 : V3) 1 ≃ₜ D
  map : V3 → X
  map_eq : ∀ x : closedBall (0 : V3) 1, map x = (parametrization x : X)
  afd : e5 e map (closedBall (0 : V3) 1)
  aBy : ∀ x : closedBall (0 : V3) 1,
    (parametrization x : X) ∈ S ↔ (x : V3) ∈ sphere (0 : V3) 1
structure bh0 (S : Set V3) where
  parametrization : sphere (0 : V3) 1 ≃ₜ S
  flatten : ∀ x ∈ S, ∃ B : Qc V3 V3,
    x ∈ B.source ∧ ∀ y ∈ B.source, y ∈ S ↔ B y 0 = 0
def dhy : Prop :=
  ∀ S : Set V3, Nonempty (bh0 S) →
    ∃ D : Set V3, Qf D ∧ frontier D = S ∧ aPk V3 D S
def bKn (Y : Type*) [Qd Y] : Prop :=
  ∀ C : Set Y, Qf C →
    ∃ D : Set Y, Qf D ∧ C ⊆ interior D ∧ IsConnected Dᶜ ∧
      ∀ (x : Y) (p : Path x x), (∀ t, p t ∉ D) →
        ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ C
def b2X [T2Space X] [ParacompactSpace X]
    (e : ι → Qc X V3) : Prop :=
  ∀ R : Set X, j3 e R → IsConnected R → Qf (frontier R) →
    bKn R →
      ∀ A : Set X, Qf A → A ⊆ R →
        ∃ K S : Set X, Qf K ∧ K ⊆ R ∧ j3 e K ∧
          S ⊆ interior R ∧ Nonempty (oG e S) ∧
          Disjoint (frontier R) S ∧ frontier K = frontier R ∪ S ∧
          (Subtype.val : R → X) ⁻¹' (A ∪ frontier R) ⊆
            interior ((Subtype.val : R → X) ⁻¹' K) ∧
          frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' S
end PoincareMT.aY
end
section
open Set Metric
open Geometry
namespace PoincareMT.aY
theorem abKx (ι : Type*) [Fintype ι] (J : Finset ι) :
    ∃ p : Qc (ι → ℝ) (ι → ℝ),
      p.source = univ ∧ p.target = ball 0 2 ∧
      (∀ x, ‖x‖ ≤ 1 → p x = x) ∧
      k7 p p.source ∧ k7 p.symm p.target ∧
      ∀ (g : ap1 J ≃ₜ ap1 J) (C : ℝ),
        0 ≤ C → (∀ x : ap1 J, ‖(g x : ι → ℝ) - x‖ ≤ C) →
        (∀ x : ap1 J, (x : ι → ℝ) ∈ frontier (ap1 J) → g x = x) →
        ∃ H : (ι → ℝ) ≃ₜ (ι → ℝ),
          (∀ x : ap1 J, H (p x) = p (g x)) ∧
          Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id (ι → ℝ)) ⟨H, H.continuous⟩
            (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
              ∀ x ∈ (ap1 J)ᶜ ∪ frontier (ap1 J), f x = x)) := by
  obtain ⟨p, hps, hpt, lP, bG1, dJQ, m5E, hcompact⟩ :=
    abLH ι J
  refine ⟨p, hps, hpt, lP, bG1, dJQ, ?_⟩
  intro g C hC hbound cW
  let g' := g.aY7 (fxK J) cW
  have hg' : ∀ x, ‖g' x - x‖ ≤ C :=
    g.abLI (fxK J) cW hC hbound
  obtain ⟨H, hH, cAH⟩ := hcompact g' C hg'
  have de1 (x : ι → ℝ) (hx : 2 ≤ ‖x‖) : H x = x :=
    cAH x (by simpa only [mem_ball_zero_iff, not_lt] using hx)
  have mSe (x : ι → ℝ) (hx : x ∉ ap1 J) : g' x = x :=
    g.b7E (fxK J) cW hx
  have abLJ := Homeomorph.abLK p m5E g' H mSe hH
    (fun y hy => cAH y (hpt ▸ hy))
  have ab8 : StarConvex ℝ (0 : ι → ℝ) (ap1 J) :=
    (gXl J).starConvex (by intro i _; simp)
  refine ⟨H, ?_, ⟨H.iYY (by norm_num) de1 ab8
    (fun x hx => abLJ x (Or.inl hx))⟩⟩
  intro x
  have he : g' x = (g x : ι → ℝ) :=
    g.bBo (fxK J) cW x.property
  simpa only [he] using hH x
end PoincareMT.aY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem qGw
    (N : aKf.{u}) (F : kW.{u}) (t : ℝ)
    {X : Set (F.slice t).carrier} (hX : IsConnected X)
    (adh : ∀ x ∈ X,
      ajR F t x F.parameters.epsilon F.parameters.C)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    (∃ H : avV (F.metric t),
      H.X = X ∧ H.epsilon = F.parameters.epsilon ∧
      H.bIU = N.l8 ∧ H.aan = F.parameters.C ∧
      Nonempty (cIv (F.metric t) H)) ∨
    (∃ Q : aBD (F.metric t) (F.connection t) F.parameters.C,
      X ⊆ Q.carrier) ∨
    (∃ Q : amn (F.metric t) F.parameters.epsilon,
      X ⊆ Q.carrier) := by
  classical
  by_cases xO : ∃ Q :
      aBD (F.metric t) (F.connection t) F.parameters.C,
      X ⊆ Q.carrier
  · exact Or.inr (Or.inl xO)
  by_cases aeV : ∃ Q : amn (F.metric t) F.parameters.epsilon,
      X ⊆ Q.carrier
  · exact Or.inr (Or.inr aeV)
  left
  let H : avV (F.metric t) :=
    { epsilon := F.parameters.epsilon
      epsilon_pos := F.parameters.epsilon_pos
      bIU := N.l8
      cgC := N.dn2
      ca8 := N.b2j
      aBZ := hepsilon
      aan := F.parameters.C
      axN := F.parameters.C_pos
      X := X
      bho := hX
      vP := {K | K.epsilon = F.parameters.epsilon}
      caps := {K | K.epsilon = F.parameters.epsilon ∧ K.aan ≤ F.parameters.C}
      cAT := by
        intro x hx
        cases adh x hx with
        | b9 K hcenter =>
          exact Or.inl ⟨K.b9, K.aaX, hcenter⟩
        | cap K he hc _ lP =>
          exact Or.inr ⟨K, ⟨he, hc⟩, lP⟩
        | component Q hmem =>
          apply (xO ?_).elim
          refine ⟨Q, ?_⟩
          rw [Q.arX] at hmem ⊢
          rw [connectedComponent_eq hmem]
          exact hX.subset_connectedComponent hx
        | round Q hmem =>
          apply (aeV ?_).elim
          refine ⟨Q, ?_⟩
          rw [Q.arX] at hmem ⊢
          rw [connectedComponent_eq hmem]
          exact hX.subset_connectedComponent hx
      aR8 := fun _ hK => hK
      aPS := fun _ hK => hK.1
      bFU := fun _ hK => hK.2 }
  exact ⟨H, rfl, rfl, rfl, rfl, N.a21 (F.metric t) H hepsilon⟩
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M38
noncomputable def kaw (S : l5.{u})
    {Q : Type*} [Qd Q]
    [Qg (Qe ℝ (Fin 3)) Q] [Qk (𝓡 3) ∞ Q]
    (g : RiemannianMetric 3 Q) (D : aO g)
    (e : Ql (𝓡 3) (𝓡 3) S.carrier Q ∞)
    (hcompact : Qf (Set.univ : Set S.carrier))
    (hconnected : IsConnected (Set.univ : Set S.carrier))
    (aeV : aC7 g D) : a4J S where
  metric := iK3 g e
  connection := kaF D e
  compact := hcompact
  connected := hconnected
  round := aabz D e aeV
attribute [local instance] bvX.az6
  bvX.aEV bvX.aKT
noncomputable def aabA (S : l5.{u})
    (x : S.carrier) (C : aDp .bFK (connectedComponent x)) :
    a4J (av7 S x) := by
  let e := (iKw S x C.bI9).trans
    (Classical.choice C.bI9.aZO)
  apply kaw (av7 S x) cwc
    iKW e ?_ (eA1 S x)
    (qGn iKW)
  change Qf (Set.univ : Set (connectedComponent x))
  exact isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp C.compact)
noncomputable def qG7 (S : l5.{u})
    (x : S.carrier)
    (C : aDp .boG (connectedComponent x)) :
    a4J (av7 S x) := by
  let d := iKw S x C.bI9
  let q := z7Y
    (Classical.choice C.bI9.aZO) d
  exact {
    metric := eBa q
    connection := mAH q
    compact := by
      change Qf (Set.univ : Set (connectedComponent x))
      exact isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp C.compact)
    connected := eA1 S x
    round := qG8 q (mAH q) }
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
noncomputable def qEH (e : ℝ ≃o ℝ)
    (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm) :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ :=
  (Diffeomorph.refl (𝓡 2) aZ ∞).prodCongr {
    toEquiv := e.toEquiv
    contMDiff_toFun := he.contMDiff
    contMDiff_invFun := hei.contMDiff }
noncomputable def qEI :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun p := (p.1, 1 - p.2)
  invFun p := (p.1, 1 - p.2)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change 1 - (1 - p.2) = p.2
      ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · change 1 - (1 - p.2) = p.2
      ring
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd)
variable (A : aZ → ℝ) (k : ℝ)
  (hA : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ A) (hk : 0 < k) (hk2 : k ≤ 1 / 2)
  (hAk : ∀ z : aZ, k < A z)
noncomputable def dsI :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ :=
  ((((qEH (efD k hk hk2)
    (fr1 k) (iKr hk hk2)).trans
      qEI).trans (z7l A k hA hk hAk)).trans
        (qEH (gPC k hk)
          (j96 k) (z7m hk))).trans
            qEI
theorem j97 (p : e8) :
    dsI A k hA hk hk2 hAk p =
      (p.1, 1 - coA k
        (dfD (k / A p.1) (1 - bYt k p.2))) := rfl
theorem z7n (z : aZ) :
    dsI A k hA hk hk2 hAk (z, 0) = (z, 0) := by
  rw [j97]
  have hl : bYt k 0 = 0 := j98 k hk hk2
  have hu : coA k 1 = 1 := z7o k hk
  simp only [hl, sub_zero, z7p, hu, sub_self]
theorem z7q (z : aZ) :
    dsI A k hA hk hk2 hAk (z, 1) = (z, 1) := by
  rw [j97]
  have hl : bYt k 1 = 1 := z7r k hk hk2
  have hu : coA k 0 = 0 := z7s k hk
  simp only [hl, sub_self, z7t, hu, sub_zero]
theorem z7u (z : aZ) :
    StrictMono (fun t : ℝ => (dsI A k hA hk hk2 hAk (z, t)).2) := by
  intro s t hst
  change 1 - coA k (dfD (k / A z) (1 - bYt k s)) <
    1 - coA k (dfD (k / A z) (1 - bYt k t))
  apply sub_lt_sub_left _ 1
  apply qEJ hk
  apply z7v
    (f4J A k hk hAk z).1
    (f4J A k hk hAk z).2
  exact sub_lt_sub_left (mzt hk hk2 hst) 1
theorem qEK (p : e8) :
    dsI A k hA hk hk2 hAk p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 ↔
      p ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have hmono := z7u A k hA hk hk2 hAk p.1
  have hzero := congrArg Prod.snd (z7n A k hA hk hk2 hAk p.1)
  have hone := congrArg Prod.snd (z7q A k hA hk hk2 hAk p.1)
  constructor
  · intro hp
    refine ⟨Set.mem_univ _, hmono.lt_iff_lt.mp ?_, hmono.lt_iff_lt.mp ?_⟩
    · simpa only [hzero] using hp.2.1
    · simpa only [hone] using hp.2.2
  · intro hp
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · simpa only [hzero] using hmono hp.2.1
    · simpa only [hone] using hmono hp.2.2
theorem z7w :
    dsI A k hA hk hk2 hAk '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) =
      Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · rintro y ⟨p, hp, rfl⟩
    exact (qEK A k hA hk hk2 hAk p).mpr hp
  · intro y hy
    refine ⟨(dsI A k hA hk hk2 hAk).symm y, ?_,
      (dsI A k hA hk hk2 hAk).apply_symm_apply y⟩
    apply (qEK A k hA hk hk2 hAk _).mp
    rw [(dsI A k hA hk hk2 hAk).apply_symm_apply]
    exact hy
theorem z7x (z : aZ) {s : ℝ}
    (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    dsI A k hA hk hk2 hAk (z, s / (1 + s)) = (z, k * s) := by
  have hden : 0 < 1 + s := by linarith
  have hy0 : 0 ≤ s / (1 + s) := (div_pos hs hden).le
  have hy8 : |s / (1 + s)| ≤ 1 / 8 := by
    rw [abs_of_nonneg hy0]
    apply (div_le_iff₀ hden).mpr
    linarith
  have mzv : k * (s / (1 + s)) / (1 - s / (1 + s)) = k * s := by
    field_simp [hden.ne']
    ring
  have hks : k * s ≤ 1 / 16 := by nlinarith
  rw [j97, gPD k hy8, mzv,
    qEL (k / A z) (by linarith), mzw k (by linarith)]
  congr 1
  ring
theorem z7y (z : aZ) {s : ℝ}
    (hsource : A z * aFY (1 + s) ≤ 5 / 32)
    (htarget : k * aFY (1 + s) ≤ 1 / 8) :
    dsI A k hA hk hk2 hAk
      (z, 1 - A z * aFY (1 + s)) = (z, 1 - k * s) := by
  have hy : 1 / 4 ≤ |1 - A z * aFY (1 + s)| :=
    (show 1 / 4 ≤ 1 - A z * aFY (1 + s) by linarith).trans
      (le_abs_self _)
  have hcancel : (k / A z) * (A z * aFY (1 + s)) =
      k * aFY (1 + s) := by field_simp [(hk.trans (hAk z)).ne']
  rw [j97, eAY k hy, sub_sub_cancel,
    qEM (k / A z) hsource, hcancel, qEN k htarget]
  change (z, 1 - k * (aFY.symm
    ((k * aFY (1 + s)) / k) - 1)) = (z, 1 - k * s)
  rw [mul_div_cancel_left₀ _ hk.ne', OrderIso.symm_apply_apply]
  congr 1
  ring
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (L : cZ ≃L[ℝ] cZ)
theorem aahG (x : cZ) :
    ‖L.symm x‖ = ‖x‖ * ‖L.symm (aAq x).val‖ := by
  conv_lhs => rw [← cLi x]
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
theorem aahH (w : aZ) {t : ℝ} (ht : 0 < t) :
    t / ‖L.symm w.val‖ ≤ ‖(L : cZ →L[ℝ] cZ)‖ * t := by
  have hk : 0 < ‖L.symm w.val‖ :=
    norm_pos_iff.mpr (cDJ L.symm w)
  have hnorm := (L : cZ →L[ℝ] cZ).le_opNorm (L.symm w.val)
  change ‖L (L.symm w.val)‖ ≤
    ‖(L : cZ →L[ℝ] cZ)‖ * ‖L.symm w.val‖ at hnorm
  rw [L.apply_symm_apply, show ‖w.val‖ = 1 by simp] at hnorm
  apply (div_le_iff₀ hk).mpr
  nlinarith [mul_le_mul_of_nonneg_left hnorm ht.le]
variable {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
  (hsize : ‖(L : cZ →L[ℝ] cZ)‖ * t ≤ (5 / 4) * ρ)
include ht hρ hsize
theorem aahI (w : aZ) :
    ρ * bwD (dHp L w)
      ((t / ‖L.symm w.val‖) / ρ) = bhX L * t := by
  have hk : 0 < ‖L.symm w.val‖ :=
    norm_pos_iff.mpr (cDJ L.symm w)
  have fq : t / ‖L.symm w.val‖ ≤ (5 / 4) * ρ :=
    (aahH L w ht).trans hsize
  rw [eZy _ _ ((div_le_iff₀ hρ).mpr fq),
    dHp]
  field_simp [hρ.ne', hk.ne'] <;> ring
theorem qJ8 {x : cZ} (hx : x ≠ 0) :
    bhX L * t < ‖cDG L ρ x‖ ↔ t < ‖L.symm x‖ := by
  have hk : 0 < ‖L.symm (aAq x).val‖ :=
    norm_pos_iff.mpr (cDJ L.symm (aAq x))
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  rw [← aahI L ht hρ hsize (aAq x),
    qFp L hρ hx, mul_lt_mul_iff_right₀ hρ,
    (eZz hc hc1).lt_iff_lt,
    div_lt_div_iff_of_pos_right hρ, div_lt_iff₀ hk, aahG L x]
omit hρ hsize in
theorem mzJ {x : cZ} (hx : t < ‖L.symm x‖) : x ≠ 0 := by
  intro hzero
  have hpos := ht.trans hx
  simpa only [hzero, map_zero, norm_zero, lt_self_iff_false] using hpos
theorem z76 :
    Set.MapsTo (cDG L ρ) {x | t < ‖L.symm x‖}
      {y | bhX L * t < ‖y‖} := by
  intro x hx
  exact (qJ8 L ht hρ hsize
    (mzJ L ht hx)).mpr hx
theorem z78 :
    Set.MapsTo (cDH L ρ) {y | bhX L * t < ‖y‖}
      {x | t < ‖L.symm x‖} := by
  intro y hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp
    ((mul_pos (c4d L) ht).trans hy)
  apply (qJ8 L ht hρ hsize
    (z8B L hρ hy0)).mp
  rw [qE5 L hρ hy0]
  exact hy
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qd M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem qHB (N : d9 g) :
    (Set.univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆
      Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
  rintro ⟨z, s⟩ ⟨_, hs⟩
  have hs0 : s = 0 := hs
  subst s
  exact ⟨Set.mem_univ z, neg_neg_of_pos (inv_pos.mpr N.epsilon_pos),
    inv_pos.mpr N.epsilon_pos⟩
theorem aahD (N : d9 g) : Qf N.lK := by
  rw [N.amF]
  exact (isCompact_univ.prod isCompact_singleton).image_of_continuousOn
    (N.acz.continuousOn.mono (qHB N))
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
theorem qJU :
    Qi (F.event T hT).aaA.inverse :=
  continuousOn_univ.mp (F.event T hT).aaA.yF.continuousOn
theorem aaho :
    Function.Injective (F.event T hT).aaA.inverse := by
  intro x y h
  have hx := (F.event T hT).aaA.z7 (Set.mem_univ x)
  have hy := (F.event T hT).aaA.z7 (Set.mem_univ y)
  exact hx.symm.trans ((congrArg (F.event T hT).aaA.map h).trans hy)
theorem z99 (i : Fin (F.event T hT).w6) :
    Qf ((F.event T hT).aaA.inverse ''
      ((F.event T hT).vP i).b9.lK) :=
  (aahD _).image (qJU F T hT)
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6)
noncomputable def gP7 : (F.slice T).carrier →
    ((F.event T hT).ah7 i).output.carrier := by
  let : Nonempty ((F.event T hT).ah7 i).output.carrier :=
    ⟨((F.event T hT).ah7 i).tip⟩
  exact Function.invFun ((F.event T hT).atJ i)
theorem qHy :
    Function.LeftInverse (gP7 F T hT i) ((F.event T hT).atJ i) := by
  let : Nonempty ((F.event T hT).ah7 i).output.carrier :=
    ⟨((F.event T hT).ah7 i).tip⟩
  exact Function.leftInverse_invFun ((F.event T hT).cJq i)
theorem aacz :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (gP7 F T hT i)
      (Set.range ((F.event T hT).atJ i)) := by
  let : Nonempty ((F.event T hT).ah7 i).output.carrier :=
    ⟨((F.event T hT).ah7 i).tip⟩
  exact ((F.event T hT).ah7 i).metric.fE3
    (F.metric T) ((F.event T hT).bJh i)
    ((F.event T hT).cJq i) ((F.event T hT).chj i)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance aaei : Nonempty e8 :=
  ⟨(aAq (0 : cZ), 0)⟩
noncomputable def aajI :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 aVW ∞ where
  toFun := ccN
  invFun x := (aAq x.val, a3p x)
  left_inv p := Prod.ext (kbw p) (fsv p)
  right_inv := iLO
  contMDiff_toFun := qKM
  contMDiff_invFun :=
    (f4U.comp_contMDiff contMDiff_subtype_val
      (fun x => x.property)).prodMk f5c
variable (phi : Ql (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
local notation "mq" => (Quotient.mk (cDR phi) :
  aVW → aSY phi)
theorem qKO (n : ℤ) (p : e8) :
    bQH phi n (ccN p) =
      ccN ((phi.toEquiv ^ (-n)) p.1, p.2 + (n : ℝ)) := by
  calc
    bQH phi n (ccN p) = ccN
        (aAq (bQH phi n (ccN p)).val,
          a3p (bQH phi n (ccN p))) :=
      (iLO _).symm
    _ = ccN ((phi.toEquiv ^ (-n)) p.1, p.2 + (n : ℝ)) := by
      rw [mA0, kbw,
        dHx, fsv, add_comm (n : ℝ)]
noncomputable def bUG (p : e8) : aSY phi :=
  mq (ccN p)
theorem aajJ (p q : e8) :
    bUG phi p = bUG phi q ↔
      ∃ n : ℤ, p.1 = (phi.toEquiv ^ (-n)) q.1 ∧ p.2 = q.2 + (n : ℝ) := by
  rw [bUG, bUG, f5v]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, ?_⟩
    · simpa only [mA0, kbw] using
        (congrArg (fun x : aVW => aAq x.val) hn).symm
    · have hs := (congrArg a3p hn).symm
      rw [dHx, fsv,
        fsv] at hs
      simpa only [add_comm (n : ℝ)] using hs
  · rintro ⟨n, hz, hs⟩
    refine ⟨n, ?_⟩
    rw [qKO, ← hz, ← hs]
theorem qKG (p : e8) :
    bGS phi (bUG phi p) = coC p.2 := by
  rw [bUG, iLR, fsv]
theorem qKQ (a b : ℝ) (oT : b - a ≤ 1) :
    Set.InjOn (bUG phi) (Set.univ ×ˢ Set.Ioo a b) := by
  intro p hp q hq hpq
  obtain ⟨n, hz, hs⟩ := (aajJ phi p q).mp hpq
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [hp.2.1, hq.2.2]
  have hhi : (n : ℝ) < 1 := by linarith [hp.2.2, hq.2.1]
  have lVa : -1 < n := by exact_mod_cast hlo
  have lVb : n < 1 := by exact_mod_cast hhi
  have hn : n = 0 := by omega
  apply Prod.ext
  · simpa only [hn, neg_zero, zpow_zero, Equiv.Perm.one_apply] using hz
  · simpa only [hn, Int.cast_zero, add_zero] using hs
theorem aajK :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ mq := by
  intro x
  let s := (bBk phi).localInverseAt x
  refine ⟨{
    toPartialEquiv := s.symm.toPartialEquiv
    open_source := s.open_target
    open_target := s.open_source
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := aajx phi x }, ?_, ?_⟩
  · simpa only [s, OpenPartialHomeomorph.coe_toPartialEquiv,
      OpenPartialHomeomorph.symm_source,
      (bBk phi).localInverseAt_symm] using
        (qKN phi).contMDiffOn
          (s := ((bBk phi).localInverseAt x).target)
  · exact (bBk phi).self_mem_localInverseAt_target
  · intro y _
    exact (congrFun ((bBk phi).localInverseAt_symm x) y).symm
theorem kbz :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (bUG phi) := by
  intro p
  exact (aajI.isLocalDiffeomorph p).comp (𝓡 3)
    (aSY phi) (aajK phi (ccN p))
noncomputable def eBk (a b : ℝ) :
    aSY phi → e8 :=
  Function.invFunOn (bUG phi) (Set.univ ×ˢ Set.Ioo a b)
theorem mCv (a b : ℝ) (oT : b - a ≤ 1) :
    Set.LeftInvOn (eBk phi a b) (bUG phi)
      (Set.univ ×ˢ Set.Ioo a b) :=
  (qKQ phi a b oT).leftInvOn_invFunOn
theorem kbA (a b : ℝ) {q : aSY phi}
    (hq : q ∈ bUG phi '' (Set.univ ×ˢ Set.Ioo a b)) :
    eBk phi a b q ∈ Set.univ ×ˢ Set.Ioo a b :=
  Function.invFunOn_mem hq
theorem kbB (a b : ℝ) :
    Set.LeftInvOn (bUG phi) (eBk phi a b)
      (bUG phi '' (Set.univ ×ˢ Set.Ioo a b)) :=
  fun _ hq => Function.invFunOn_eq hq
theorem mCw (a b : ℝ) (oT : b - a ≤ 1) :
    ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (eBk phi a b)
      (bUG phi '' (Set.univ ×ˢ Set.Ioo a b)) := by
  rintro y ⟨x, hx, hxy⟩
  let hlocal := kbz phi x
  let s := hlocal.localInverse
  have hy : y ∈ s.source := hxy ▸ hlocal.localInverse_mem_source
  have hsy : s y = x := by
    rw [← hxy]
    exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have hs : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ s y :=
    hlocal.contmdiffOn_localInverse.contMDiffAt (s.open_source.mem_nhds hy)
  have hD : IsOpen ((Set.univ : Set aZ) ×ˢ Set.Ioo a b) :=
    isOpen_univ.prod isOpen_Ioo
  have hsd : s y ∈ Set.univ ×ˢ Set.Ioo a b := hsy ▸ hx
  have hn : ∀ᶠ z in 𝓝 y, s z ∈ Set.univ ×ˢ Set.Ioo a b :=
    hs.continuousAt.preimage_mem_nhds (hD.mem_nhds hsd)
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [s.open_source.mem_nhds hy, hn] with z hz hsz
  have bIw : z ∈ bUG phi '' (Set.univ ×ˢ Set.Ioo a b) :=
    ⟨s z, hsz, hlocal.localInverse_right_inv hz⟩
  apply qKQ phi a b oT
    (kbA phi a b bIw) hsz
  rw [kbB phi a b bIw, hlocal.localInverse_right_inv hz]
noncomputable def aajL (a b : ℝ) (oT : b - a ≤ 1) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 (aSY phi) ∞ where
  toFun := bUG phi
  invFun := eBk phi a b
  source := Set.univ ×ˢ Set.Ioo a b
  target := bUG phi '' (Set.univ ×ˢ Set.Ioo a b)
  map_source' := fun _ hx => Set.mem_image_of_mem _ hx
  map_target' := fun {_} hy => kbA phi a b hy
  left_inv' := mCv phi a b oT
  right_inv' := kbB phi a b
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := (kbz phi).isOpenMap _
    (isOpen_univ.prod isOpen_Ioo)
  contMDiffOn_toFun := (kbz phi).contMDiff.contMDiffOn
  contMDiffOn_invFun := mCw phi a b oT
theorem aajm :
    bUG phi '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) =
      {q | bGS phi q ≠ coC 0} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩ he
    rw [qKG] at he
    obtain ⟨n, hn⟩ := (kaj p.2 0).mp he
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith [hp.2.1]
    have hnlt : (n : ℝ) < 1 := by linarith [hp.2.2]
    have hlo : 0 < n := by exact_mod_cast hnpos
    have hhi : n < 1 := by exact_mod_cast hnlt
    omega
  · intro hq
    obtain ⟨x, rfl⟩ := (dsU phi).surjective q
    let y := bQH phi (-⌊a3p x⌋) x
    have hyq : mq y = mq x := kby phi _ x
    have ht : 0 ≤ a3p y ∧ a3p y < 1 := by
      dsimp [y]
      rw [dHx, Int.cast_neg]
      have hlo := Int.floor_le (a3p x)
      have hhi := Int.lt_floor_add_one (a3p x)
      constructor <;> linarith
    have hne : a3p y ≠ 0 := by
      intro he
      apply hq
      calc
        bGS phi (mq x) = bGS phi (mq y) :=
          congrArg (bGS phi) hyq.symm
        _ = coC (a3p y) := iLR phi y
        _ = coC 0 := congrArg coC he
    refine ⟨(aAq y.val, a3p y),
      ⟨Set.mem_univ _, lt_of_le_of_ne ht.1 hne.symm, ht.2⟩, ?_⟩
    change mq (ccN (aAq y.val, a3p y)) = mq x
    rw [iLO]
    exact hyq
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
noncomputable def ccM : ℝ ≃o ℝ :=
  (OrderIso.subRight (1 : ℝ)).trans
    ((eZW a ha ha1).trans (OrderIso.addLeft 1))
theorem qKb (t : ℝ) :
    ccM ha ha1 t = 1 + cUX a (t - 1) := rfl
theorem qKc (t : ℝ) :
    (ccM ha ha1).symm t =
      1 + (eZW a ha ha1).symm (t - 1) := by
  apply (ccM ha ha1).injective
  rw [OrderIso.apply_symm_apply]
  change t = 1 + eZW a ha ha1
    (1 + (eZW a ha ha1).symm (t - 1) - 1)
  rw [add_sub_cancel_left, OrderIso.apply_symm_apply]
  ring
theorem kbo {t : ℝ} (ht : 1 / 4 ≤ |t - 1|) :
    ccM ha ha1 t = t := by
  rw [qKb, mB6 a ht]
  ring
theorem mB7 {t : ℝ} (ht : 1 / 4 ≤ |t - 1|) :
    (ccM ha ha1).symm t = t := by
  apply (ccM ha ha1).injective
  rw [OrderIso.apply_symm_apply, kbo ha ha1 ht]
@[simp] theorem aahO : ccM ha ha1 0 = 0 :=
  kbo ha ha1 (by norm_num)
@[simp] theorem afxp : ccM ha ha1 1 = 1 := by
  rw [qKb, sub_self,
    qJ9 a (by norm_num : |(0 : ℝ)| ≤ 1 / 8)]
  ring
@[simp] theorem afxq : ccM ha ha1 2 = 2 :=
  kbo ha ha1 (by norm_num)
@[simp] theorem qKd : (ccM ha ha1).symm 0 = 0 :=
  mB7 ha ha1 (by norm_num)
@[simp] theorem qKe : (ccM ha ha1).symm 1 = 1 := by
  apply (ccM ha ha1).injective
  simp
@[simp] theorem afxr : (ccM ha ha1).symm 2 = 2 :=
  mB7 ha ha1 (by norm_num)
theorem aahP : ContDiff ℝ ∞ (ccM ha ha1) := by
  change ContDiff ℝ ∞ (fun t : ℝ => 1 + cUX a (t - 1))
  exact contDiff_const.add ((kbn a).comp
    (contDiff_id.sub contDiff_const))
theorem aahQ :
    ContDiff ℝ ∞ (ccM ha ha1).symm := by
  rw [show ((ccM ha ha1).symm : ℝ → ℝ) = _ from
    funext (qKc ha ha1)]
  exact contDiff_const.add ((aahM ha ha1).comp
    (contDiff_id.sub contDiff_const))
noncomputable def dfR :
    Ql (𝓡 3) (𝓡 3) cZ cZ ∞ where
  toFun := bwF (ccM ha ha1).symm
  invFun := bwF (ccM ha ha1)
  left_inv := fsc _ (qKd ha ha1)
  right_inv := fsc _ (aahO ha ha1)
  contMDiff_toFun := (fsd _ (aahQ ha ha1)
    (1 / 2) 1 (by norm_num) (fun t ht => by
      rw [mB7 ha ha1 (by
        rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
        linarith), one_mul])).contMDiff
  contMDiff_invFun := (fsd _ (aahP ha ha1)
    (1 / 2) 1 (by norm_num) (fun t ht => by
      rw [kbo ha ha1 (by
        rw [abs_of_nonpos (by linarith : t - 1 ≤ 0)]
        linarith), one_mul])).contMDiff
theorem qKf (x : cZ) :
    ‖dfR ha ha1 x‖ = (ccM ha ha1).symm ‖x‖ := by
  apply gPT _ (qKd ha ha1)
  intro t ht
  simpa using (ccM ha ha1).symm.monotone ht
theorem kbf :
    MapsTo (dfR ha ha1) (Metric.ball 0 2) (Metric.ball 0 2) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, qKf]
  have h := (ccM ha ha1).symm.strictMono
    (show ‖x‖ < 2 by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  simpa using h
theorem aago :
    dfR ha ha1 '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  ext y
  obtain ⟨x, rfl⟩ := (dfR ha ha1).surjective y
  change dfR ha ha1 x ∈
      dfR ha ha1 '' Metric.closedBall 0 1 ↔
      dfR ha ha1 x ∈ Metric.closedBall 0 1
  have himage : dfR ha ha1 x ∈
      dfR ha ha1 '' Metric.closedBall 0 1 ↔
      x ∈ Metric.closedBall 0 1 := by
    constructor
    · rintro ⟨z, hz, heq⟩
      exact (dfR ha ha1).injective heq ▸ hz
    · exact mem_image_of_mem _
  rw [himage]
  simp only [Metric.mem_closedBall, dist_zero_right, qKf]
  rw [← qKe ha ha1,
    (ccM ha ha1).symm.le_iff_le]
  rw [qKe]
theorem aagr (z : aZ) {s : ℝ}
    (hs : |s| ≤ a / 8) :
    dfR ha ha1 ((1 + s) • z.val) = (1 + s / a) • z.val := by
  have hpos : 0 < 1 + s := by have h := (abs_le.mp hs).1; linarith
  change bwF (ccM ha ha1).symm ((1 + s) • z.val) = _
  rw [bwF, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    show ‖z.val‖ = 1 by simp, mul_one, smul_smul, div_mul_cancel₀ _ hpos.ne',
    qKc, add_sub_cancel_left,
    aahN ha ha1 hs]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (C : ahm A)
  {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
noncomputable def eZK : ahm A := by
  let e := eZI ha ha8
  let f := C.map ∘ e
  let g := e.symm ∘ C.inverse
  have hmaps : Set.MapsTo e (Metric.ball 0 2) (Metric.ball 0 2) :=
    aaa4 ha ha8
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    C.agA.comp e.contMDiff.contMDiffOn hmaps
  have hsub : f '' Metric.ball 0 2 ⊆ C.map '' Metric.ball 0 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_image_of_mem _ (hmaps hx)
  have hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    e.symm.contMDiff.comp_contMDiffOn (C.yF.mono hsub)
  have hleft : Set.LeftInvOn g f (Metric.ball 0 2) := by
    intro x hx
    change e.symm (C.inverse (C.map (e x))) = x
    rw [C.tA (hmaps hx), e.symm_apply_apply]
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
theorem aabm (x : cZ) :
    (eZK C ha ha8).map x =
      C.map (eZI ha ha8 x) := rfl
theorem kaC :
    (eZK C ha ha8).closedBall =
      C.map '' Metric.closedBall 0 (3 / 2) := by
  change (C.map ∘ eZI ha ha8) '' Metric.closedBall 0 1 = _
  rw [Set.image_comp, aaa7]
theorem aabn :
    C.map '' Metric.ball 0 1 ⊆ (eZK C ha ha8).closedBall := by
  rw [kaC]
  exact Set.image_mono (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by norm_num)))
theorem aabj (z : aZ) {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    (eZK C ha ha8).map ((1 - s) • z.val) =
      C.map (((3 / 2) * ((1 + a * s / 2) / (1 + a * s))) • z.val) := by
  rw [aabm, aaa9 ha ha8 z hs]
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem aadw {g₀ : k5}
    {S : l5.{u}} {g : RiemannianMetric 3 S.carrier} {h : ℝ}
    (C : cm6 g₀ S g h) : Qf C.domain := by
  let : CompactSpace C.carrier := isCompact_iff_compactSpace.mp C.cBG
  let : CompactSpace C.domain := C.homeomorph.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance
theorem qH9 {n : ℕ} {M : Type u} [Qd M]
    [Qg (Qe ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
    [T3Space M] (g : RiemannianMetric n M) :
    Qi (fun p : M × M => g.edist p.1 p.2) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qe ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous,
      fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change Qi (fun p : M × M => EDist.edist p.1 p.2)
  exact continuous_edist
theorem kaP (g₀ : k5) (r : ℝ) :
    IsOpen (g₀.metric.ball 0 r) :=
  isOpen_lt ((qH9 g₀.metric).comp
    (continuous_const.prodMk continuous_id)) continuous_const
theorem qIa (g₀ : k5) (r : ℝ) :
    IsClosed {x | g₀.metric.edist 0 x ≤ ENNReal.ofReal r} :=
  isClosed_le ((qH9 g₀.metric).comp
    (continuous_const.prodMk continuous_id)) continuous_const
theorem aadx {g₀ : k5}
    {S : l5.{u}} {g : RiemannianMetric 3 S.carrier} {h : ℝ}
    (C : cm6 g₀ S g h) :
    ∃ r : ℝ, 0 < r ∧
      g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r := by
  have hr : 0 < g₀.s9.radius + 4 := by
    linarith [g₀.s9.radius_pos]
  have hcompact := aadw C
  rw [C.domain_eq, C.chf] at hcompact
  apply aadh (kaP _ _)
    (isPathConnected_ball _ _ hr).isConnected
  · let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : cZ → Type _) :=
      ⟨g₀.metric.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) 0 0 < _
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr
  · apply hcompact.isBounded.subset
    intro x hx
    exact (show g₀.metric.edist 0 x <
      ENNReal.ofReal (g₀.s9.radius + 4) from hx).le
  · exact z7V g₀ _
theorem aady (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (i : Fin (F.event T hT).w6) :
    ∃ r : ℝ, 0 < r ∧
      F.n5.metric.ball 0
        (F.n5.s9.radius + 4) = Metric.ball 0 r ∧
      (F.event T hT).atJ i ''
        (((F.event T hT).ah7 i).at6 '' Metric.closedBall 0 r) =
          ((F.event T hT).caps i).carrier := by
  obtain ⟨r, hr, hball⟩ := aadx ((F.event T hT).caps i)
  let b := F.n5.metric.ball 0
    (F.n5.s9.radius + 4)
  have hclosure : closure b ⊆ {x | F.n5.metric.edist 0 x ≤
      ENNReal.ofReal (F.n5.s9.radius + 4)} := by
    apply closure_minimal ?_ (qIa _ _)
    intro x hx
    exact (show F.n5.metric.edist 0 x <
      ENNReal.ofReal (F.n5.s9.radius + 4) from hx).le
  have hsub : closure b ⊆ F.n5.metric.ball 0
      (F.n5.s9.radius + 5) := by
    intro x hx
    exact (hclosure hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
      linarith [F.n5.s9.radius_pos])).mpr (by linarith))
  have hcompact : Qf (closure b) := by
    change Qf (closure (F.n5.metric.ball 0
      (F.n5.s9.radius + 4)))
    rw [hball, closure_ball _ hr.ne']
    exact isCompact_closedBall _ _
  have hcont := ((F.event T hT).ah7 i).c2I.continuousOn.mono hsub
  have himage : closure (((F.event T hT).ah7 i).at6 '' b) =
      ((F.event T hT).ah7 i).at6 '' closure b :=
    (closure_minimal (Set.image_mono subset_closure)
      (hcompact.image_of_continuousOn hcont).isClosed).antisymm hcont.image_closure
  refine ⟨r, hr, hball, ?_⟩
  rw [← (F.event T hT).b6F i]
  change _ = (F.event T hT).atJ i ''
    closure (((F.event T hT).ah7 i).at6 '' b)
  rw [himage]
  change _ = (F.event T hT).atJ i ''
    (((F.event T hT).ah7 i).at6 '' closure
      (F.n5.metric.ball 0 (F.n5.s9.radius + 4)))
  rw [hball, closure_ball _ hr.ne']
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
theorem mzH (B C : ahm A)
    (hBC : B.map 0 ∈ C.map '' Metric.ball (0 : cZ) 2) :
    ∃ e : Ql (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
    ∃ L : cZ ≃L[ℝ] cZ,
    ∃ b : ℝ,
      (L : cZ →L[ℝ] cZ) =
        fderiv ℝ (fun x => C.inverse (B.map x)) 0 ∧
      0 < b ∧ b < 1 ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 →
        e (B.map x) = C.map (C.inverse (B.map 0) + L (b • x))) ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 →
        C.inverse (B.map 0) + L (b • x) ∈ Metric.ball 0 2) ∧
      (∀ y : A.carrier, y ∉ B.map '' Metric.closedBall 0 (3 / 2) → e y = y) := by
  obtain ⟨L, hL, r, hr, E, hE, ec5⟩ :=
    aafd B C hBC
      (ka8 B 1 (by norm_num))
      (show B.map 0 ∈ B.map '' Metric.ball 0 1 from ⟨0, by simp, rfl⟩)
  let f : cZ → cZ :=
    fun x => C.inverse (B.map 0) + L x
  have hf : Qi f := continuous_const.add L.continuous
  have hf0 : f 0 ∈ Metric.ball (0 : cZ) 2 := by
    simpa only [f, map_zero, add_zero] using cUV C hBC
  obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hf0))
  obtain ⟨s, b, hb, hb1, cY6, hs, _, aafe, _⟩ :=
    mBv B (min r t) (lt_min hr ht)
  have abK (x : cZ) (hx : ‖x‖ ≤ 5 / 4) :
      ‖b • x‖ < min r t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left hx hb.le).trans_lt cY6
  refine ⟨s.trans E, L, b, hL, hb, hb1, ?_, ?_, ?_⟩
  · intro x hx
    change E (s (B.map x)) = C.map (C.inverse (B.map 0) + L (b • x))
    rw [hs x hx]
    exact hE (b • x) ((abK x hx).trans_le (min_le_left r t))
  · intro x hx
    change f (b • x) ∈ Metric.ball 0 2
    apply hball
    simpa only [Metric.mem_ball, dist_zero_right] using
      (abK x hx).trans_le (min_le_right r t)
  · intro y hy
    change E (s y) = y
    have cQ : y ∉ B.map '' Metric.ball 0 1 := by
      intro hmem
      exact hy ((Set.image_mono
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
          (by norm_num)))) hmem)
    rw [aafe y hy, ec5 y cQ]
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem z7N (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (hcount : (F.event T hT).w6 = 0)
    (aPF : ∀ x : (F.slice (F.event T hT).kQ).carrier,
      x ∉ (F.event T hT).acu →
        Nonempty (aYj
          (av7 (F.slice (F.event T hT).kQ) x)) ∨
        Nonempty (a4J
          (av7 (F.slice (F.event T hT).kQ) x))) :
    Nonempty (fqC F T hT) := by
  classical
  let : IsEmpty (Fin (F.event T hT).w6) := by
    rw [hcount]
    infer_instance
  have hcompact := F.aLV (F.event T hT).kQ
    (gPG F hT (F.event T hT).ayz
      (F.event T hT).ag9.le)
  obtain ⟨n, r, D, wD⟩ :=
    mzD (F.slice (F.event T hT).kQ) hcompact
  let kind : Fin n → iGH := fun i =>
    if r i ∈ (F.event T hT).acu then .awG else
      if Nonempty (aYj
        (av7 (F.slice (F.event T hT).kQ) (r i))) then
        .gNA else .f2z
  have dV8 (i : Fin n) : kind i = .awG ↔
      r i ∈ (F.event T hT).acu := by
    by_cases hi : r i ∈ (F.event T hT).acu
    · simp [kind, hi]
    · simp only [kind, if_neg hi]
      split <;> simp_all
  have hpost (y : (F.slice T).carrier) : y ∈ (F.event T hT).at5 := by
    rw [iKu F T hT hcount]
    exact Set.mem_univ y
  let C : a8b (F.slice (F.event T hT).kQ) (F.slice T) := {
    a4D := n
    piece := fun i => av7 (F.slice (F.event T hT).kQ) (r i)
    dQu := fun i =>
      kad (F.slice (F.event T hT).kQ) hcompact (r i)
    dGD := fun i =>
      eA1 (F.slice (F.event T hT).kQ) (r i)
    kind := kind
    bA8 := fun i => (F.event T hT).abT.map '' D.region i
    awG := fun i hi => by
      have hr := (dV8 i).mp hi
      rw [wD i, kac F T hT hcount hr]
      exact z7M F T hT hcount (r i) hr
    c3e := fun i hi => by
      refine ⟨(F.event T hT).abT.map (r i), ?_⟩
      rw [wD i, kac F T hT hcount ((dV8 i).mp hi)]
    ede := by
      apply Set.eq_univ_of_forall
      intro y
      let x := (F.event T hT).abT.inverse y
      have cv3 : x ∈ (F.event T hT).acu :=
        (F.event T hT).abT.axZ.subset (Set.mem_image_of_mem _ (hpost y))
      have bci : x ∈ ⋃ i, D.region i := by
        rw [D.cover]
        exact Set.mem_univ x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp bci
      have cIG : x ∈ connectedComponent (r i) := (wD i).subset hi
      have f4L : r i ∈ connectedComponent x := by
        rw [← connectedComponent_eq cIG]
        exact mem_connectedComponent
      have gPH := (qEV F T hT hcount).connectedComponent_subset
        cv3 f4L
      exact Set.mem_iUnion.mpr ⟨⟨i, (dV8 i).mpr gPH⟩,
        ⟨x, hi, (F.event T hT).abT.z7 (hpost y)⟩⟩
    fqy := fun i j hij hi hj => by
      apply Set.disjoint_left.mpr
      rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
      have cv3 := gPF F T hT hcount ((dV8 i).mp hi)
        ((wD i).subset hx)
      have dT0 := gPF F T hT hcount ((dV8 j).mp hj)
        ((wD j).subset hy)
      have hxy := (F.event T hT).abT.tA.injOn cv3 dT0
        (hxz.trans hyz.symm)
      exact Set.disjoint_left.mp (D.pairwise_disjoint i j hij) hx (hxy.symm ▸ hy)
    bundles := fun i hi => by
      have hr : r i ∉ (F.event T hT).acu := by
        intro hr
        simp [kind, hr] at hi
      by_cases hb : Nonempty (aYj
        (av7 (F.slice (F.event T hT).kQ) (r i)))
      · exact hb
      · simp [kind, hr, hb] at hi
    fqz := fun i hi => by
      have hr : r i ∉ (F.event T hT).acu := by
        intro hr
        simp [kind, hr] at hi
      have hb : ¬ Nonempty (aYj
          (av7 (F.slice (F.event T hT).kQ) (r i))) := by
        intro hb
        simp [kind, hr, hb] at hi
      exact (aPF (r i) hr).resolve_left hb
    reconstruction := {
      initial := F.slice (F.event T hT).kQ
      disjoint_union := D
      operations := .refl } }
  exact ⟨{
    conclusion := C
    gNx := { moO := fun i => isEmptyElim i } }⟩
end PoincareMT.M38
end
section
universe u
namespace PoincareMT
theorem z3Q : dBp.{u} := by
  exact ⟨z3R, z3O⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u v w
namespace PoincareMT
namespace aAF
def reindex {n n' : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}}
    (D : aAF pieces C) (e : Fin n' ≃ Fin n) :
    aAF (fun j : Fin n' => pieces (e j)) C where
  region := fun j => D.region (e j)
  aKS := fun j => D.aKS (e j)
  by2 := fun j => D.by2 (e j)
  identify := fun j => D.identify (e j)
  pairwise_disjoint := by
    intro i j hij
    exact D.pairwise_disjoint (e i) (e j) (fun h => hij (e.injective h))
  cover := by
    apply Set.Subset.antisymm
    · intro x _
      exact Set.mem_univ x
    · intro x _
      have hx : x ∈ ⋃ i, D.region i := by
        rw [D.cover]
        exact Set.mem_univ x
      rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨e.symm i, by simpa using hi⟩
def j9r {n n' : ℕ} {pieces : Fin n → l5.{u}}
    {dfB : Fin n' → l5.{u}}
    {C : l5.{u}}
    (D : aAF pieces C) (e : Fin n' ≃ Fin n)
    (he : ∀ j, dfB j = pieces (e j)) :
    aAF dfB C := by
  have h : dfB = fun j => pieces (e j) := funext he
  rw [h]
  exact D.reindex e
end aAF
namespace aAG
def j9r {n n' : ℕ} {pieces : Fin n → l5.{u}}
    {dfB : Fin n' → l5.{u}}
    {C : l5.{u}}
    (S : aAG pieces C) (e : Fin n' ≃ Fin n)
    (he : ∀ j, dfB j = pieces (e j)) :
    aAG dfB C where
  initial := S.initial
  disjoint_union := S.disjoint_union.j9r e he
  operations := S.operations
end aAG
structure c4a {ι : Type v}
    (pieces : ι → l5.{u}) (C : l5.{u}) where
  count : ℕ
  index : Fin count ≃ ι
  assembly : aAG (fun j => pieces (index j)) C
namespace c4a
def z4v {n : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}}
    (S : aAG pieces C) : c4a pieces C where
  count := n
  index := Equiv.refl (Fin n)
  assembly := S
def reindex {ι : Type v} {κ : Type w}
    {pieces : ι → l5.{u}}
    {dfB : κ → l5.{u}}
    {C : l5.{u}}
    (S : c4a pieces C) (e : ι ≃ κ)
    (he : ∀ i, dfB (e i) = pieces i) : c4a dfB C where
  count := S.count
  index := S.index.trans e
  assembly := S.assembly.j9r (Equiv.refl (Fin S.count)) (fun j => he (S.index j))
noncomputable def cUj {ι : Type v}
    {pieces : ι → l5.{u}}
    {A B : l5.{u}}
    (S : c4a pieces A)
    (d : Ql (𝓡 3) (𝓡 3) A.carrier B.carrier ∞) :
    c4a pieces B where
  count := S.count
  index := S.index
  assembly := S.assembly.cUj d
end c4a
instance afwq {M : Type u} [Qd M]
    [Qm M] [BorelSpace M]
    [Qg (Qe ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (I : bf9 N) (L : bGE I) :
    Fintype (bpg I L) := inferInstance
noncomputable instance afwr {M : Type u} [Qd M]
    [Qm M] [BorelSpace M]
    [Qg (Qe ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (I : bf9 N) (L : bGE I)
    (e : bpg I L) :
    Fintype (fqB I L e) := by
  unfold fqB
  exact Fintype.ofFinite _
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private structure z35 (F : kW.{u}) (T : ℝ) where
  time : ℝ
  nonnegative : 0 ≤ time
  before : time < T
  anchor : time = 0 ∨ time ∈ F.lG
  gNy : Disjoint F.lG (Set.Ioo time T)
private structure z36 (F : kW.{u}) (T r : ℝ) where
  time : ℝ
  nonnegative : 0 ≤ time
  before : time < T
  iJ8 : r < time
  predecessor : ℝ
  fqA : predecessor = 0 ∨ predecessor ∈ F.lG
  dGE : predecessor < time
  ezp : Disjoint F.lG (Set.Ioc predecessor time)
  f2A : Disjoint F.lG (Set.Ioo time T)
  vO : Set.Icc predecessor time ⊆ F.vO
  transport : Ql (𝓡 3) (𝓡 3)
    (F.slice predecessor).carrier (F.slice time).carrier ∞
  myt : ∀ x, transport x =
    (F.am3 predecessor time dGE vO
      ezp).identify ⟨time, ⟨dGE.le, le_rfl⟩⟩ x
variable {M : Type u} [Qd M] [Qm M] [BorelSpace M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
private noncomputable def z37
    (G : eOz N)
    (T : ℝ) (hT : T ∈ G.flow.lG) :
    z35 G.flow T := by
  classical
  have ljT : 0 ≤ T :=
    G.flow.ao7 (G.flow.aiI hT)
  have bqc : T ≠ 0 := by
    intro h
    exact G.flow.cAv (h ▸ hT)
  have myu : 0 < T := lt_of_le_of_ne ljT bqc.symm
  let bounded := (G.cRf (Set.Icc 0 T) isCompact_Icc).toFinset
  have gwW : ∀ s : ℝ, s ∈ bounded ↔
      s ∈ G.flow.lG ∧ 0 ≤ s ∧ s ≤ T := by
    intro s
    simp only [bounded, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc]
  let earlier := insert 0 (bounded.filter (fun s => s < T))
  have hzero : 0 ∈ earlier := Finset.mem_insert_self _ _
  let p := earlier.max' ⟨0, hzero⟩
  have hp_mem : p ∈ earlier := earlier.max'_mem _
  have z38 : 0 ≤ p := earlier.le_max' 0 hzero
  have f4A : p < T := by
    rcases Finset.mem_insert.mp hp_mem with hp | hp
    · simpa only [hp] using myu
    · exact (Finset.mem_filter.mp hp).2
  have z39 : p = 0 ∨ p ∈ G.flow.lG := by
    rcases Finset.mem_insert.mp hp_mem with hp | hp
    · exact Or.inl hp
    · exact Or.inr ((gwW p).mp (Finset.mem_filter.mp hp).1).1
  refine
    { time := p
      nonnegative := z38
      before := f4A
      anchor := z39
      gNy := ?_ }
  apply Set.disjoint_left.mpr
  intro s hs hps
  have z4a :=
    G.flow.ao7 (G.flow.aiI hs)
  have hs_mem : s ∈ earlier := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨(gwW s).mpr
      ⟨hs, z4a, hps.2.le⟩, hps.2⟩)
  exact (not_lt_of_ge (earlier.le_max' s hs_mem)) hps.1
private noncomputable def qCV
    (G : eOz N)
    (T : ℝ) (hT : T ∈ G.flow.lG)
    (r : ℝ) (hr : r < T) : z36 G.flow T r := by
  let P := z37 G T hT
  let q := (max P.time r + T) / 2
  have hmax : max P.time r < T := max_lt P.before hr
  have gsr : max P.time r < q := by dsimp [q]; linarith
  have hqT : q < T := by dsimp [q]; linarith
  have hpq : P.time < q := (le_max_left P.time r).trans_lt gsr
  have hrq : r < q := (le_max_right P.time r).trans_lt gsr
  have aeP : Disjoint G.flow.lG (Set.Ioc P.time q) := by
    apply Set.disjoint_left.mpr
    intro s hs hsI
    exact Set.disjoint_left.mp P.gNy hs
      ⟨hsI.1, hsI.2.trans_lt hqT⟩
  have aw7 : Disjoint G.flow.lG (Set.Ioo q T) := by
    apply Set.disjoint_left.mpr
    intro s hs hsI
    exact Set.disjoint_left.mp P.gNy hs ⟨hpq.trans hsI.1, hsI.2⟩
  have hdomain : Set.Icc P.time q ⊆ G.flow.vO := by
    intro s hs
    rw [G.azJ]
    exact P.nonnegative.trans hs.1
  exact
    { time := q
      nonnegative := P.nonnegative.trans hpq.le
      before := hqT
      iJ8 := hrq
      predecessor := P.time
      fqA := P.anchor
      dGE := hpq
      ezp := aeP
      f2A := aw7
      vO := hdomain
      transport := (G.flow.am3 P.time q hpq hdomain aeP).identify
        ⟨q, ⟨hpq.le, le_rfl⟩⟩
      myt := fun _ => rfl }
private noncomputable def qCW
    (G : eOz N)
    (L : bIG G.flow)
    (T : ℝ) (hT : T ∈ G.flow.lG)
    [hN : Nonempty (G.flow.slice T).carrier] :
    cn9 G.flow T hT := by
  let E := G.flow.event T hT
  let R := qCV G T hT E.kQ E.ag9
  let C := Classical.choice (L.fZt T hT)
  exact
    { blz := R.time
      qnd := R.nonnegative
      gNw := R.before
      conclusion := C.conclusion.eX6
        (E.abr ⟨R.time, ⟨R.iJ8.le, R.before⟩⟩)
      moH := fun _ => R.iJ8
      moI := fun hE => (hE.false (Classical.choice hN)).elim
      gNx := fun _ i => C.gNx.moO i
      j43 := fun hE => (hE.false (Classical.choice hN)).elim
      predecessor := R.predecessor
      fqA := R.fqA
      dGE := R.dGE
      ezp := R.ezp
      f2A := R.f2A
      j44 := R.vO
      iGC := R.transport
      qne := R.myt }
private noncomputable def qCX
    (G : eOz N)
    (L : bIG G.flow)
    (T : ℝ) (hT : T ∈ G.flow.lG)
    [hE : IsEmpty (G.flow.slice T).carrier] :
    cn9 G.flow T hT := by
  let E := G.flow.aPe T hT
  let R := qCV G T hT E.kQ E.ag9
  let C := Classical.choice (L.moL T hT)
  exact
    { blz := R.time
      qnd := R.nonnegative
      gNw := R.before
      conclusion := C.conclusion.eX6
        (E.abr ⟨R.time, ⟨R.iJ8.le, R.before⟩⟩)
      moH := fun hN => (hE.false (Classical.choice hN)).elim
      moI := fun _ => R.iJ8
      gNx := fun hN => (hE.false (Classical.choice hN)).elim
      j43 := fun _ => C.qnl
      predecessor := R.predecessor
      fqA := R.fqA
      dGE := R.dGE
      ezp := R.ezp
      f2A := R.f2A
      j44 := R.vO
      iGC := R.transport
      qne := R.myt }
private noncomputable def iJ9
    (G : eOz N)
    (L : bIG G.flow)
    (T : ℝ) (hT : T ∈ G.flow.lG) :
    cn9 G.flow T hT := by
  classical
  exact if hN : Nonempty (G.flow.slice T).carrier then
    by
      letI := hN
      exact qCW G L T hT
  else
    by
      letI := not_nonempty_iff.mp hN
      exact qCX G L T hT
noncomputable def z4b
    (G : eOz N)
    (L : bIG G.flow) (H : ℝ) :
    qnh G.flow H where
  admissible := L.admissible
  moK := L
  event := fun T hT _ => iJ9 G L T hT
  zul := by
    intro T hT _ hN
    have ajQ : iJ9 G L T hT =
        qCW G L T hT := by
      unfold iJ9
      exact dif_pos hN
    rw [ajQ]
    rfl
  zum := by
    intro T hT _ hE
    have hN : ¬ Nonempty (G.flow.slice T).carrier :=
      fun h => hE.false (Classical.choice h)
    have ajQ : iJ9 G L T hT =
        qCX G L T hT := by
      unfold iJ9
      exact dif_neg hN
    rw [ajQ]
    rfl
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
def z4g : Prop :=
  ∀ {M : Type u} [Qd M] [Qm M] [BorelSpace M]
    [Qg (Qe ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (I : bf9 N),
    Nonempty (f2y I)
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qd M] [Qm M] [BorelSpace M]
  [Qg (Qe ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
noncomputable def z4d (I : bf9 N) :
    bGE I where
  c3H := (I.global.certificate.cRf
    (Set.Icc 0 I.b2J.bWV) isCompact_Icc).toFinset
  eX7 := Set.Finite.coe_toFinset _
theorem z4e (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (i : Fin (a13 I L e).conclusion.a4D)
    (S : iGD I.global.certificate.flow I.b2J.bWV
      I.iGE.event e.1 (eX8 I L e) (a13 I L e) i) :
    ∃ e' : bpg I L,
      S.dV7 = e'.1 ∧ HEq S.qng (a13 I L e') := by
  have hnonneg : 0 ≤ S.dV7 :=
    I.global.certificate.flow.ao7
      (I.global.certificate.flow.aiI S.target_mem)
  have hmem : S.dV7 ∈ (↑L.c3H : Set ℝ) := by
    rw [L.eX7]
    exact ⟨S.target_mem, hnonneg, S.j45⟩
  exact ⟨⟨S.dV7, hmem⟩, rfl, HEq.rfl⟩
end PoincareMT
end
section
open Set Metric EuclideanGeometry
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M74.efA
variable {Y : l5.{u}} (D : efA Y)
def f4D : Set Y.carrier := {D.second.symm 0}ᶜ
noncomputable def cDC (x : Y.carrier) : cZ := by
  classical
  exact if x ∈ D.first.source then ccK (D.first x)
    else if x ∈ D.second.source then efC (D.second x)
    else cDD (D.b9.symm x)
noncomputable def cLd (q0 : aZ) (z : cZ) : Y.carrier := by
  classical
  exact if ‖z‖ < 2 then D.first.symm (c4c z)
    else if 2 < ‖z‖ then D.second.symm (eZw z)
    else D.b9 (dWZ q0 z)
theorem f4E {x : Y.carrier} (hx : x ∈ D.first.source) :
    D.cDC x = ccK (D.first x) := by
  simp only [cDC, if_pos hx]
theorem f4F {x : Y.carrier} (hx : x ∈ D.second.source) :
    D.cDC x = efC (D.second x) := by
  have hn : x ∉ D.first.source := fun h => disjoint_left.mp D.disjoint h hx
  simp only [cDC, if_neg hn, if_pos hx]
theorem iKl (q : aZ) :
    D.cDC (D.b9 (q, 0)) = cDD (q, 0) := by
  have hn₁ : D.b9 (q, 0) ∉ D.first.source :=
    fun h => D.b2I q (Or.inl h)
  have hn₂ : D.b9 (q, 0) ∉ D.second.source :=
    fun h => D.b2I q (Or.inr h)
  rw [cDC, if_neg hn₁, if_neg hn₂, D.b9.left_inv (D.j9E q)]
theorem myF {p : e8} (hp : p ∈ D.b9.source) :
    D.cDC (D.b9 p) = cDD p := by
  rcases p with ⟨q, s⟩
  rw [D.eZv] at hp
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [D.f4E (D.j9S q s ⟨hp.2.1, hs⟩),
      D.eAW q s ⟨hp.2.1, hs⟩, z6Q q hs]
  · subst s
    exact D.iKl q
  · rw [D.f4F (D.j9T q s ⟨hs, hp.2.2⟩),
      D.efB q s ⟨hs, hp.2.2⟩]
    exact z6R q hs
theorem z6S : D.cDC (D.second.symm 0) = 0 := by
  rw [D.f4F (D.second.map_target (D.eZx 0)),
    D.second.right_inv (D.eZx 0), qD9]
theorem qEd {p : e8} (hp : p ∈ D.b9.source) :
    D.b9 p ∈ D.f4D := by
  intro heq
  apply qEe p
  rw [← D.myF hp, heq, D.z6S]
theorem z6T {x : Y.carrier} (hx : x ∈ D.first.source) :
    x ∈ D.f4D := by
  intro heq
  rw [heq] at hx
  exact disjoint_left.mp D.disjoint hx (D.second.map_target (D.eZx 0))
theorem qDw {x : Y.carrier} (hx : x ∈ D.second.source) :
    D.second x = 0 ↔ x = D.second.symm 0 := by
  constructor
  · intro h
    have heq := D.second.left_inv hx
    rw [h] at heq
    exact heq.symm
  · rintro rfl
    exact D.second.right_inv (D.eZx 0)
theorem myI (q0 : aZ) {x : Y.carrier}
    (hx : x ∈ D.f4D) : D.cLd q0 (D.cDC x) = x := by
  rcases D.myD x with hx₁ | hx₂ | ⟨q, rfl⟩
  · have hn := mem_ball_zero_iff.mp (my7 (D.first x))
    rw [D.f4E hx₁, cLd, if_pos hn, j9U,
      D.first.left_inv hx₁]
  · have hne : D.second x ≠ 0 := fun h => hx ((D.qDw hx₂).mp h)
    have hn := z6v hne
    rw [D.f4F hx₂, cLd, if_neg (not_lt_of_ge hn.le),
      if_pos hn, z6u, D.second.left_inv hx₂]
  · rw [D.iKl, cLd, j9V, z6U,
      if_neg (lt_irrefl 2), if_neg (lt_irrefl 2), qEf]
theorem qDA (q0 : aZ) (z : cZ) :
    D.cLd q0 z ∈ D.f4D ∧
      D.cDC (D.cLd q0 z) = z := by
  rcases lt_trichotomy ‖z‖ 2 with hz | hz | hz
  · rw [cLd, if_pos hz]
    have hx := D.first.map_target (D.iKm (c4c z))
    refine ⟨D.z6T hx, ?_⟩
    rw [D.f4E hx, D.first.right_inv (D.iKm _)]
    exact my6 (mem_ball_zero_iff.mpr hz)
  · have hn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
    have hi : dWZ q0 z = (bDK q0 z, 0) := by
      simp only [dWZ, hz, qDy]
    rw [cLd, hz, if_neg (lt_irrefl 2), if_neg (lt_irrefl 2), hi]
    refine ⟨D.qEd (D.j9E _), ?_⟩
    rw [D.iKl, ← hi, mzb q0 hn]
  · rw [cLd, if_neg (not_lt_of_ge hz.le), if_pos hz]
    have hx := D.second.map_target (D.eZx (eZw z))
    refine ⟨?_, ?_⟩
    · intro heq
      apply z6w hz
      have h := D.second.right_inv (D.eZx (eZw z))
      rw [heq, D.second.right_inv (D.eZx 0)] at h
      exact h.symm
    · rw [D.f4F hx, D.second.right_inv (D.eZx _)]
      exact qEa hz
theorem z6V (q0 : aZ) {p : e8}
    (hp : p ∈ D.b9.source) :
    D.cLd q0 (cDD p) = D.b9 p := by
  rw [← D.myF hp]
  exact D.myI q0 (D.qEd hp)
theorem z5r (q0 : aZ) {z : cZ}
    (hz : z ≠ 0) (hp : dWZ q0 z ∈ D.b9.source) :
    D.cLd q0 z = D.b9 (dWZ q0 z) := by
  have h := D.z6V q0 hp
  rwa [mzb q0 hz] at h
theorem z6W (q0 : aZ) :
    D.cLd q0 0 = D.first.symm 0 := by
  simp [cLd]
theorem z5w (q0 : aZ) {x : Y.carrier}
    (hx : x ∈ D.f4D) : D.cDC x = 0 ↔ x = D.first.symm 0 := by
  constructor
  · intro h
    have heq := D.myI q0 hx
    rw [h, D.z6W q0] at heq
    exact heq.symm
  · rintro rfl
    rw [D.f4E (D.first.map_target (D.iKm 0)),
      D.first.right_inv (D.iKm 0), qD6]
theorem z5x (x : Y.carrier) :
    D.swap.cDC x = inversion 0 2 (D.cDC x) := by
  rcases D.myD x with hx | hx | ⟨q, rfl⟩
  · rw [D.swap.f4F hx, D.f4E hx]
    rfl
  · rw [D.swap.f4E hx, D.f4F hx]
    exact (inversion_inversion 0 (by norm_num : (2 : ℝ) ≠ 0) (ccK (D.second x))).symm
  · have hcenter : D.swap.b9 (q, 0) = D.b9 (q, 0) := by
      change D.b9 (q, -0) = D.b9 (q, 0)
      rw [neg_zero]
    calc
      D.swap.cDC (D.b9 (q, 0)) = cDD (q, 0) := by
        rw [← hcenter, D.swap.iKl]
      _ = inversion 0 2 (D.cDC (D.b9 (q, 0))) := by
        rw [D.iKl, z6x]
        simp only [dHl, neg_zero]
end PoincareMT.M74.efA
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
set_option linter.style.haveILetI false in
theorem aAG.qK6
    {n : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}}
    (R : aAG pieces C)
    [Qn C.carrier]
    (i : Fin n)
    (hconn : IsConnected (Set.univ : Set (pieces i).carrier)) :
    Qn (pieces i).carrier := by
  letI : ConnectedSpace (pieces i).carrier := connectedSpace_iff_univ.mpr hconn
  letI : LocallyPathConnectedSpace (pieces i).carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qe ℝ (Fin 3))
      (pieces i).carrier
  letI : PathConnectedSpace (pieces i).carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  have bUb : ∀ x : (pieces i).carrier,
      Subsingleton (FundamentalGroup (pieces i).carrier x) := by
    intro x
    obtain ⟨y, ⟨D⟩⟩ := R.qCS i x
    exact D.jW5
  exact l6u
    (pieces i).carrier bUb
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem qK5
    {M : Type u} [Qd M] [Qm M] [BorelSpace M]
    [Qg (Qe ℝ (Fin 3)) M]
    [Qk (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] [Qn M]
    {N : aPs (M := M)}
    (I : bf9 N) :
    Qn (I.global.certificate.flow.slice 0).carrier := by
  let e := I.global.certificate.cH0.toHomeomorph.symm
  exact e.toHomotopyEquiv.simplyConnectedSpace
end PoincareMT
end
section
open Set
open scoped Topology Manifold ContDiff
namespace Poincare.Topology
theorem adOm
    {X : Type*} [Qd X] {C R W : Set X} {p : X}
    (bSD : IsClosed C) (i8M : closure (interior C) = C)
    (erE : C ⊆ closure R) (hpC : p ∈ C) (hW : IsOpen W) (hpW : p ∈ W)
    (hconnected : IsPreconnected (W ∩ R))
    (afW : Disjoint (W ∩ R) (frontier C)) :
    W ∩ R ⊆ interior C ∧ W ∩ closure R ⊆ C := by
  have egq : p ∈ closure (interior C) := i8M.symm ▸ hpC
  obtain ⟨z, hzW, hzC⟩ := mem_closure_iff.mp egq W hW hpW
  have dDN : z ∈ closure R := erE (interior_subset hzC)
  obtain ⟨q, ⟨hqW, hqC⟩, hqR⟩ :=
    mem_closure_iff.mp dDN (W ∩ interior C) (hW.inter isOpen_interior) ⟨hzW, hzC⟩
  have kH : W ∩ R ⊆ interior C :=
    beV hconnected afW ⟨q, ⟨hqW, hqR⟩, hqC⟩
  exact ⟨kH, hW.inter_closure.trans
    (closure_minimal (kH.trans interior_subset) bSD)⟩
end Poincare.Topology
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qg (Qe ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adOn
    (e : D.ajr) (q : D.regions) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {C L : Set M} (bSD : IsClosed C) (i8M : closure (interior C) = C)
    (erE : C ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ q))
    (hpC : (D.edge e.1 e.2).map t ∈ C)
    (hL : IsClosed L) (hpL : (D.edge e.1 e.2).map t ∉ L)
    (afW : frontier C ⊆ acU D.centers D.radius ∪ L)
    {N : Set M} (hN : N ∈ 𝓝 ((D.edge e.1 e.2).map t)) :
    ∃ W : Set M, IsOpen W ∧ (D.edge e.1 e.2).map t ∈ W ∧ W ⊆ N ∧
      W ⊆ (chartAt (Qe ℝ (Fin 2)) (e.1.1 : M)).source ∧ Disjoint W L ∧
      W ∩ connectedComponentIn (acU D.centers D.radius)ᶜ q ⊆ interior C ∧
      W ∩ closure (connectedComponentIn (acU D.centers D.radius)ᶜ q) ⊆ C := by
  let K := acU D.centers D.radius
  let R := connectedComponentIn Kᶜ q
  let c := chartAt (Qe ℝ (Fin 2)) (e.1.1 : M)
  have hsource : (D.edge e.1 e.2).map '' Icc (0 : ℝ) 1 ⊆ c.source := by
    rintro p ⟨s, hs, rfl⟩
    rw [D.kAf e s]
    exact c.map_target (D.adNY e ⟨s, hs, rfl⟩)
  have ewL : (D.edge e.1 e.2).map t ∈ c.source :=
    hsource ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  have cQ : N ∩ (c.source ∩ Lᶜ) ∈ 𝓝 ((D.edge e.1 e.2).map t) :=
    Filter.inter_mem hN (Filter.inter_mem (c.open_source.mem_nhds ewL)
      (hL.isOpen_compl.mem_nhds hpL))
  obtain ⟨W, U, V, hW, hpW, d8A, _, _, hU, hV, _, asY, ffo⟩ :=
    lfi
      (fun a : D.ajr => D.edge a.1 a.2) e (e.1.1 : M)
      (D.bzX e.1 e.2) hsource
      (fun a hae _ hz => (D.fbo e a hae.symm hz).1) ht cQ
  rw [D.cGI] at asY
  obtain ⟨upper, lower, _, hpair, _, _, j4, jG⟩ :=
    D.r3Y e ht (hW.mem_nhds hpW) asY
      hU.isConnected.isPreconnected hV.isConnected.isPreconnected hU.nonempty hV.nonempty
      ffo.1 ffo.2
  have hpK : (D.edge e.1 e.2).map t ∈ K := by
    dsimp only [K]
    rw [← D.cGI]
    exact mem_iUnion.mpr ⟨e, t, Ioo_subset_Icc_self ht, rfl⟩
  have a2U : q = D.biG e ∨ q = D.biH e := by
    apply (D.fF8 e t ht q).mp
    refine ⟨erE hpC, ?_⟩
    intro aMk
    exact connectedComponentIn_subset _ _ (interior_subset aMk) hpK
  have hconnected : IsPreconnected (W ∩ R) := by
    rcases (hpair q).mpr a2U with hq | hq
    · change IsPreconnected (W ∩ connectedComponentIn Kᶜ q)
      rw [hq, j4]
      exact hU.isConnected.isPreconnected
    · change IsPreconnected (W ∩ connectedComponentIn Kᶜ q)
      rw [hq, jG]
      exact hV.isConnected.isPreconnected
  have kO : Disjoint (W ∩ R) (frontier C) := by
    apply disjoint_left.mpr
    rintro z ⟨hzW, hzR⟩ avH
    rcases afW avH with hzK | hzL
    · exact connectedComponentIn_subset _ _ hzR hzK
    · exact (d8A hzW).2.2 hzL
  obtain ⟨hinterior, hclosure⟩ := Poincare.Topology.adOm
    bSD i8M erE hpC hW hpW hconnected kO
  exact ⟨W, hW, hpW, fun _ hz => (d8A hz).1, fun _ hz => (d8A hz).2.1,
    disjoint_left.mpr (fun z hzW hzL => (d8A hzW).2.2 hzL), hinterior, hclosure⟩
theorem adOo
    (e : D.ajr) (q : D.regions) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {C L : Set M} (bSD : IsClosed C) (i8M : closure (interior C) = C)
    (erE : C ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ q))
    (hpC : (D.edge e.1 e.2).map t ∈ C)
    (hL : IsClosed L) (hpL : (D.edge e.1 e.2).map t ∉ L)
    (afW : frontier C ⊆ acU D.centers D.radius ∪ L) :
    ∃ W : Set M, IsOpen W ∧ (D.edge e.1 e.2).map t ∈ W ∧
      W ∩ closure (connectedComponentIn (acU D.centers D.radius)ᶜ q) ⊆ C := by
  obtain ⟨W, hW, hpW, _, _, _, _, hcover⟩ :=
    D.adOn e q ht
      bSD i8M erE hpC hL hpL afW (N := univ) Filter.univ_mem
  exact ⟨W, hW, hpW, hcover⟩
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qg (Qe ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
variable (D : afO (M := M))
def ele (cut : D.ajr → Bool → ℝ) (a : D.ajr) : Set M :=
  (D.edge a.1 a.2).map '' Icc (cut a false) (1 - cut a true)
omit [T2Space M] in
theorem i8L {cut : D.ajr → Bool → ℝ}
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3)) (a : D.ajr) :
    0 < cut a false ∧ cut a false < 1 - cut a true ∧ 1 - cut a true < 1 := by
  have h0 := j8 a false
  have h1 := j8 a true
  exact ⟨h0.1, by linarith [h0.2, h1.2], by linarith [h1.1]⟩
omit [T2Space M] in
theorem adNZ {cut : D.ajr → Bool → ℝ}
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3)) (a : D.ajr) :
    D.ele cut a ⊆ (D.edge a.1 a.2).map '' Ioo (0 : ℝ) 1 := by
  apply image_mono
  intro t ht
  have h := D.i8L j8 a
  exact ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.2⟩
omit [T2Space M] in
theorem adN0 {cut : D.ajr → Bool → ℝ}
    (j8 : ∀ a b, cut a b ∈ Ioo (0 : ℝ) (1 / 3))
    {a b : D.ajr} (hab : a ≠ b) :
    Disjoint (D.ele cut a) ((D.edge b.1 b.2).map '' Icc (0 : ℝ) 1) :=
  (Poincare.Topology.nxI
    (D.bzX a.1 a.2) (fun _ hq => (D.fbo a b hab hq).1)).mono_left
      (D.adNZ j8 a)
omit [T2Space M] in
theorem adN1
    {cut : D.ajr → Bool → ℝ} (a : D.ajr) :
    (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 ⊆
      (D.ahk a false '' Icc 0 (cut a false)) ∪
        D.ele cut a ∪ (D.ahk a true '' Icc 0 (cut a true)) := by
  rintro q ⟨t, ht, rfl⟩
  by_cases h0 : t ≤ cut a false
  · exact Or.inl (Or.inl ⟨t, ⟨ht.1, h0⟩, rfl⟩)
  by_cases h1 : t ≤ 1 - cut a true
  · exact Or.inl (Or.inr ⟨t, ⟨(lt_of_not_ge h0).le, h1⟩, rfl⟩)
  · apply Or.inr
    rw [D.nxJ]
    exact ⟨t, ⟨(lt_of_not_ge h1).le, ht.2⟩, rfl⟩
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
noncomputable def nxQ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℝ))
@[simp] theorem afE4 (q : ℝ × ℝ) :
    nxQ q = (q.1, -q.2) := rfl
@[simp] theorem afE5 (q : ℝ × ℝ) :
    nxQ.symm q = (q.1, -q.2) := rfl
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qg (Qe ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adOl (e : D.ajr) (q : D.regions)
    (hq : q = D.biG e ∨ q = D.biH e)
    (C : Qc (Qe ℝ (Fin 2)) M)
    (L : Qe ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (G : Qc ℝ ℝ) (h : ℝ → ℝ)
    {a b l r : ℝ} (hab : a ≤ b) (hla : l < a) (hbr : b < r)
    (ha : 0 < a) (hb : b < 1) (caK : G.source = Ioo l r)
    (hmono : StrictMonoOn G G.source) (hh : ContDiffOn ℝ ∞ h G.target)
    (dv5 : ∀ x ∈ G.target, L.symm (x, h x) ∈ C.source)
    (r7 : ∀ t ∈ G.source, (D.edge e.1 e.2).map t = C (L.symm (G t, h (G t)))) :
    ∃ (A : Qe ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)) (f : ℝ → ℝ) (α β δ : ℝ),
      (∀ z, (A z).1 = (L z).1) ∧ ContDiffOn ℝ ∞ f G.target ∧
      (∀ x ∈ G.target, A.symm (x, f x) ∈ C.source) ∧
      (∀ t ∈ G.source, (D.edge e.1 e.2).map t = C (A.symm (G t, f (G t)))) ∧
      α < G a ∧ G b < β ∧ 0 < δ ∧
      ∀ x ∈ Ioo α β, ∀ z : ℝ, |z| < δ →
        A.symm (x, f x + z) ∈ C.source ∧
        (C (A.symm (x, f x + z)) ∈ acU D.centers D.radius ↔ z = 0) ∧
        (C (A.symm (x, f x + z)) ∈ connectedComponentIn
          (acU D.centers D.radius)ᶜ q ↔ 0 < z) ∧
        (0 ≤ z → C (A.symm (x, f x + z)) ∈ closure (connectedComponentIn
          (acU D.centers D.radius)ᶜ q)) := by
  let F := cy1 C L
  have hsource (x : ℝ) (hx : x ∈ G.target) :
      m8.symm (x, h x) ∈ F.source := by
    refine ⟨mem_univ _, ?_⟩
    change L.symm (m8 (m8.symm (x, h x))) ∈ C.source
    simpa only [m8.apply_symm_apply] using dv5 x hx
  have hmap (t : ℝ) (ht : t ∈ G.source) : (D.edge e.1 e.2).map t =
      F (m8.symm (G t, h (G t))) := by
    simpa only [F, d4B, m8.apply_symm_apply] using r7 t ht
  obtain ⟨α, β, δ, upper, lower, hα, hβ, hδ, hne, hpair, ajU⟩ :=
    D.adNR e F G h hab hla hbr ha hb caK hmono hh hsource hmap
  have ghH (x : ℝ) (hx : x ∈ Ioo α β) (z : ℝ) (hz : |z| < δ) := ajU x hx z hz
  simp only [F, d4B, m8.apply_symm_apply] at ghH
  have hdis : Disjoint
      (connectedComponentIn (acU D.centers D.radius)ᶜ upper)
      (connectedComponentIn (acU D.centers D.radius)ᶜ lower) := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact hne (Subtype.ext (D.i8J upper upper.property lower lower.property
      ((connectedComponentIn_eq hp).trans (connectedComponentIn_eq hp').symm)))
  have j4 (x : ℝ) (hx : x ∈ Ioo α β) (z : ℝ) (hz : |z| < δ) :
      C (L.symm (x, h x + z)) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ upper ↔ 0 < z := by
    have hloc := ghH x hx z hz
    refine ⟨?_, hloc.2.2.1⟩
    intro hp
    rcases lt_trichotomy z 0 with hneg | hzero | hpos
    · exact False.elim (disjoint_left.mp hdis hp (hloc.2.2.2.1 hneg))
    · exact False.elim (connectedComponentIn_subset _ _ hp (hloc.2.1.mpr hzero))
    · exact hpos
  have jG (x : ℝ) (hx : x ∈ Ioo α β) (z : ℝ) (hz : |z| < δ) :
      C (L.symm (x, h x + z)) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ lower ↔ z < 0 := by
    have hloc := ghH x hx z hz
    refine ⟨?_, hloc.2.2.2.1⟩
    intro hp
    rcases lt_trichotomy z 0 with hneg | hzero | hpos
    · exact hneg
    · exact False.elim (connectedComponentIn_subset _ _ hp (hloc.2.1.mpr hzero))
    · exact False.elim (disjoint_left.mp hdis (hloc.2.2.1 hpos) hp)
  rcases (hpair q).mpr hq with hqu | hql
  · subst q
    refine ⟨L, h, α, β, δ, fun _ => rfl, hh, dv5, r7, hα, hβ, hδ, ?_⟩
    intro x hx z hz
    have hloc := ghH x hx z hz
    exact ⟨hloc.1.2, hloc.2.1, j4 x hx z hz, hloc.2.2.2.2.1⟩
  · subst q
    let A := L.trans nxQ
    have hA (x y : ℝ) : A.symm (x, y) = L.symm (x, -y) := rfl
    have hAz (x z : ℝ) : A.symm (x, -h x + z) = L.symm (x, h x + -z) := by
      rw [hA]
      congr 2
      ring
    refine ⟨A, fun x => -h x, α, β, δ, fun _ => rfl, hh.neg, ?_, ?_, hα, hβ, hδ, ?_⟩
    · intro x hx
      simpa only [hA, neg_neg] using dv5 x hx
    · intro t ht
      simpa only [hA, neg_neg] using r7 t ht
    · intro x hx z hz
      have hz' : |-z| < δ := by simpa only [abs_neg] using hz
      have hloc := ghH x hx (-z) hz'
      rw [hAz]
      refine ⟨hloc.1.2, ?_, ?_, fun h => hloc.2.2.2.2.2 (neg_nonpos.mpr h)⟩
      · simpa only [neg_eq_zero] using hloc.2.1
      · simpa only [neg_neg_iff_pos] using jG x hx (-z) hz'
end afO
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qg (Qe ℝ (Fin 2)) M] [Qk (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adQk
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (hlocal : ∀ p q, q ∈ (P p).carrier →
      (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles))
    (x : D.vertices → Bool × Bool → M)
    (lC : ∀ p i, (P p).a3F i ⊆
      (chartAt (Qe ℝ (Fin 2)) (x p i)).source) :
    ∃ (ε : ℝ) (B : ∀ p, aeO.aqm (P p) (x p))
      (cut : D.ajr → Bool → ℝ),
      0 < ε ∧ (∀ p, (B p).scale = ε) ∧
      ∀ (a : D.ajr) (terminal : Bool), cut a terminal ∈ Ioo (0 : ℝ) (1 / 3) ∧
        ∃ (i j : Bool × Bool) (k : Fin 3), i ≠ j ∧ (k = 1 ∨ k = 2) ∧
          (((B (D.afi a terminal)).face i).boundary k).map '' Icc (0 : ℝ) 1 =
            D.ahk a terminal '' Icc 0 (cut a terminal) ∧
          (((B (D.afi a terminal)).face j).boundary k).map '' Icc (0 : ℝ) 1 =
            D.ahk a terminal '' Icc 0 (cut a terminal) ∧
          ∀ s, s = i ∨ s = j →
            (((B (D.afi a terminal)).face s).boundary k).map 0 =
              (D.afi a terminal : M) ∧
            (((B (D.afi a terminal)).face s).boundary k).map 1 =
              D.ahk a terminal (cut a terminal) ∧
            ∃ A : Qc ℝ ℝ,
              A (B (D.afi a terminal)).scale = cut a terminal ∧
              Icc 0 (B (D.afi a terminal)).scale ⊆ A.source ∧
              StrictMonoOn A A.source ∧ ContDiffOn ℝ ∞ A A.source ∧
              ContDiffOn ℝ ∞ A.symm A.target ∧
              ∀ u ∈ Icc 0 (B (D.afi a terminal)).scale,
                D.ahk a terminal (A u) =
                  (P (D.afi a terminal)).aBb s
                    (if k = 1 then (0, u) else (u, 0)) := by
  classical
  choose ρ hρ adJ using fun p => (P p).adMx (x p) (lC p)
  have azl (e : D.ajr × Bool) := D.adOq
    (P (D.afi e.1 e.2)) (hlocal (D.afi e.1 e.2)) e.1
    (t₀ := if e.2 then 1 else 0) (d := if e.2 then -1 else 1)
    (by cases e.2 <;> norm_num)
    (by cases e.2 <;> rfl)
  choose horizontal sign δ A hsign hδ oT hzero hsource hmono hsmooth d5t
    yQ hbound mo kH j6 using azl
  have cQ (e : D.ajr × Bool) : ∀ᶠ t in 𝓝 (0 : ℝ), A e t < 1 / 3 := by
    have hA0 : 0 ∈ (A e).source := hsource e (left_mem_Icc.mpr (hδ e).le)
    have hcont := (A e).continuousAt hA0
    have hlt : A e 0 < 1 / 3 := by rw [hzero e]; norm_num
    exact hcont.eventually_lt continuousAt_const hlt
  have biR : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ p, t < ρ p) ∧ ∀ e, t < δ e ∧ A e t < 1 / 3 :=
    (eventually_all.mpr (fun p => Iio_mem_nhds (hρ p))).and
      (eventually_all.mpr (fun e =>
        (show ∀ᶠ t in 𝓝 (0 : ℝ), t < δ e from Iio_mem_nhds (hδ e)).and (cQ e)))
  obtain ⟨l, r, h0, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp biR
  let ε := r / 2
  have hε : 0 < ε := half_pos h0.2
  have au7 := hsub (show ε ∈ Ioo l r from
    ⟨h0.1.trans hε, half_lt_self h0.2⟩)
  choose B jg using fun p => adJ p ε hε (au7.1 p)
  refine ⟨ε, B, (fun a b => A (a, b) ε), hε, jg, ?_⟩
  intro a terminal
  let e : D.ajr × Bool := (a, terminal)
  have hu : ε ∈ Ioc 0 (δ e) := ⟨hε, (au7.2 e).1.le⟩
  refine ⟨⟨(mo e ε hu).1, (au7.2 e).2⟩, ?_⟩
  have himage (i : Bool × Bool)
      (hi : (if (if horizontal e then i.1 else i.2) then (1 : ℝ) else -1) = sign e) :
      D.ahk a terminal '' Icc 0 (A e ε) =
        (fun v => (P (D.afi a terminal)).aBb i
          (bNW (horizontal e) 1 v)) '' Icc 0 ε := by
    simpa only [e, ← D.nxP] using (kH e i hi).2 ε hu
  have ads (i : Bool × Bool)
      (hi : (if (if horizontal e then i.1 else i.2) then (1 : ℝ) else -1) = sign e) :
      (((B (D.afi a terminal)).face i).boundary
        (if horizontal e then 2 else 1)).map '' Icc (0 : ℝ) 1 =
          D.ahk a terminal '' Icc 0 (A e ε) := by
    rw [himage i hi]
    cases hk : horizontal e
    · simpa only [hk, Bool.false_eq_true, ite_false, bNW, one_mul, jg,
        aeO.a7C] using
          (B (D.afi a terminal)).dkX i
    · simpa only [hk, ite_true, bNW, one_mul, jg,
        aeO.a7B] using
          (B (D.afi a terminal)).c8t i
  have bOB (i : Bool × Bool)
      (hi : (if (if horizontal e then i.1 else i.2) then (1 : ℝ) else -1) = sign e) :
      (((B (D.afi a terminal)).face i).boundary
        (if horizontal e then 2 else 1)).map 0 = (D.afi a terminal : M) ∧
      (((B (D.afi a terminal)).face i).boundary
        (if horizontal e then 2 else 1)).map 1 = D.ahk a terminal (A e ε) := by
    have hmap : D.ahk a terminal (A e ε) =
        (P (D.afi a terminal)).aBb i
          (bNW (horizontal e) 1 ε) := by
      simpa only [e, ← D.nxP] using (kH e i hi).1 ε ⟨hε.le, hu.2⟩
    cases hk : horizontal e
    · constructor
      · simpa only [hk, Bool.false_eq_true, ite_false, zero_mul, Prod.mk_zero_zero,
          aeO.c8m] using
          (B (D.afi a terminal)).dkV i 0 (by norm_num)
      · simpa only [hk, Bool.false_eq_true, ite_false, one_mul, jg,
          bNW] using
          ((B (D.afi a terminal)).dkV i 1 (by norm_num)).trans
            (by simpa only [hk, Bool.false_eq_true, ite_false, bNW, one_mul, jg] using hmap.symm)
    · constructor
      · simpa only [hk, ite_true, zero_mul, Prod.mk_zero_zero,
          aeO.c8m] using
          (B (D.afi a terminal)).c8l i 0 (by norm_num)
      · simpa only [hk, ite_true, one_mul, jg, bNW] using
          ((B (D.afi a terminal)).c8l i 1 (by norm_num)).trans
            (by simpa only [hk, ite_true, bNW, one_mul, jg] using hmap.symm)
  have biy (i : Bool × Bool)
      (hi : (if (if horizontal e then i.1 else i.2) then (1 : ℝ) else -1) = sign e) :
      ∃ A' : Qc ℝ ℝ,
        A' (B (D.afi a terminal)).scale = A e ε ∧
        Icc 0 (B (D.afi a terminal)).scale ⊆ A'.source ∧
        StrictMonoOn A' A'.source ∧ ContDiffOn ℝ ∞ A' A'.source ∧
        ContDiffOn ℝ ∞ A'.symm A'.target ∧
        ∀ u ∈ Icc 0 (B (D.afi a terminal)).scale,
          D.ahk a terminal (A' u) =
            (P (D.afi a terminal)).aBb i
              (if (if horizontal e then (2 : Fin 3) else 1) = 1 then (0, u) else (u, 0)) := by
    have ahM : Icc (0 : ℝ) (B (D.afi a terminal)).scale ⊆ Icc 0 (δ e) := by
      rw [jg]
      exact Icc_subset_Icc_right hu.2
    refine ⟨A e, by rw [jg], ahM.trans (hsource e),
      hmono e, hsmooth e, d5t e, ?_⟩
    intro u hu
    have h := (kH e i hi).1 u (ahM hu)
    cases hk : horizontal e <;>
      simpa only [e, ← D.nxP, hk, Bool.false_eq_true,
        ite_false, ite_true, bNW, one_mul,
        show (2 : Fin 3) ≠ 1 by decide] using h
  rcases hsign e with hsign | hsign <;> cases hk : horizontal e
  · refine ⟨(false, true), (true, true), 1, by decide, by decide,
      by simpa [hk] using ads (false, true) (by simp [hk, hsign]),
      by simpa [hk] using ads (true, true) (by simp [hk, hsign]), ?_⟩
    intro s hs
    rcases hs with rfl | rfl <;>
      exact ⟨by simpa [hk] using (bOB _ (by simp [hk, hsign])).1,
        by simpa [hk] using (bOB _ (by simp [hk, hsign])).2,
        by simpa [hk] using biy _ (by simp [hk, hsign])⟩
  · refine ⟨(true, false), (true, true), 2, by decide, by decide,
      by simpa [hk] using ads (true, false) (by simp [hk, hsign]),
      by simpa [hk] using ads (true, true) (by simp [hk, hsign]), ?_⟩
    intro s hs
    rcases hs with rfl | rfl <;>
      exact ⟨by simpa [hk] using (bOB _ (by simp [hk, hsign])).1,
        by simpa [hk] using (bOB _ (by simp [hk, hsign])).2,
        by simpa [hk] using biy _ (by simp [hk, hsign])⟩
  · refine ⟨(false, false), (true, false), 1, by decide, by decide,
      by simpa [hk] using ads (false, false) (by simp [hk, hsign]),
      by simpa [hk] using ads (true, false) (by simp [hk, hsign]), ?_⟩
    intro s hs
    rcases hs with rfl | rfl <;>
      exact ⟨by simpa [hk] using (bOB _ (by simp [hk, hsign])).1,
        by simpa [hk] using (bOB _ (by simp [hk, hsign])).2,
        by simpa [hk] using biy _ (by simp [hk, hsign])⟩
  · refine ⟨(false, false), (false, true), 2, by decide, by decide,
      by simpa [hk] using ads (false, false) (by simp [hk, hsign]),
      by simpa [hk] using ads (false, true) (by simp [hk, hsign]), ?_⟩
    intro s hs
    rcases hs with rfl | rfl <;>
      exact ⟨by simpa [hk] using (bOB _ (by simp [hk, hsign])).1,
        by simpa [hk] using (bOB _ (by simp [hk, hsign])).2,
        by simpa [hk] using biy _ (by simp [hk, hsign])⟩
end afO
end PoincareMT.Topology.Surface
end
