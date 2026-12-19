/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.CharP.Two
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import PoincareCore.Part091
import PoincareCore.Part089
import PoincareCore.Part090
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => FundamentalGroup
local notation:max "Qh" => AddCircle
local notation:max "Qi" => DecidableEq
local notation:max "Qj" => ContinuousOn
local notation:max "Qk" => Continuous
local notation:max "Ql" => Multiplicative
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => PreAbstractSimplicialComplex
local notation:max "Qo" => ContMDiffOn
local notation:max "Qp" => LipschitzOnWith
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => ChartedSpace
local notation:max "Qs" => PathConnectedSpace
local notation:max "Qt" => IsClopen
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem ftb (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {x : E} (hx : x ∈ closure (interior K.space)) :
    ∃ s ∈ K.faces, s.card = Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) := by
  classical
  let S : Set (Finset E) :=
    {s | s ∈ K.faces ∧ affineSpan ℝ (s : Set E) ≠ ⊤}
  have hS : S.Finite := hK.subset (fun _ hs => hs.1)
  let : Finite S := hS.to_subtype
  let A : S → AffineSubspace ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  have kZ : ∀ s, A s ≠ ⊤ := fun s => s.property.2
  let T : Set (Finset E) :=
    {s | s ∈ K.faces ∧ affineSpan ℝ (s : Set E) = ⊤}
  have hT : T.Finite := hK.subset (fun _ hs => hs.1)
  let P : Set E := ⋃ s ∈ T, convexHull ℝ (s : Set E)
  have hP : IsClosed P :=
    (hT.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have kO : interior K.space \ ⋃ s, (A s : Set E) ⊆ P := by
    intro y hy
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp (interior_subset hy.1)
    have hspan : affineSpan ℝ (s : Set E) = ⊤ := by
      by_contra hnot
      exact hy.2 (mem_iUnion.mpr
        ⟨⟨s, hs, hnot⟩, convexHull_subset_affineSpan _ hys⟩)
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, hspan⟩, hys⟩
  have hclosure : interior K.space ⊆
      closure (interior K.space \ ⋃ s, (A s : Set E)) := by
    simpa only [sdiff_eq_compl_inter, inter_comm] using
      (AffineSubspace.eg1 A kZ).open_subset_closure_inter
        isOpen_interior
  have m66 : interior K.space ⊆ P := hclosure.trans (closure_minimal kO hP)
  have hxP : x ∈ P := closure_minimal m66 hP hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hxP
  refine ⟨s, hs.1, ?_, hxs⟩
  have hrange : range ((↑) : s → E) = (s : Set E) := by ext y; simp
  have hspan : affineSpan ℝ (range ((↑) : s → E)) = ⊤ := by
    rw [hrange]
    exact hs.2
  simpa using (K.indep hs.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp hspan
theorem dZM (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {x : E} (hx : x ∈ interior K.space) :
    ∃ s ∈ K.faces, s.card = Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) :=
  K.ftb hK (subset_closure hx)
theorem kmS (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty) {x : E} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, s.card = Module.finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (s : Set E) := by
  have oD : closure (interior K.space) = K.space := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne,
      (K.adC hK).isClosed.closure_eq]
  exact K.ftb hK (oD.symm ▸ hx)
theorem fxg (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty) {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  have hsne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hsne
  obtain ⟨t, ht, htcard, hxt⟩ := K.kmS hK hcv hne
    (K.convexHull_subset_space hs (intrinsicInterior_subset hx))
  exact ⟨t, ht, K.aIr hs ht hx hxt, htcard⟩
end Geometry.SimplicialComplex
end
section
open Set
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem Convex.rmq {Q d : Set E} (hQ : Convex ℝ Q)
    (hzero : (0 : E) ∈ interior Q) (hd : d ⊆ frontier Q) :
    convexJoin ℝ {0} d ∩ frontier Q = d := by
  apply Subset.antisymm
  · rintro x ⟨hxd, hxf⟩
    obtain ⟨y, hy, r, hr, hxy⟩ := (aTU d x).mp hxd
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (by
      intro he
      have hx0 : x = 0 := by simpa only [← he, zero_smul] using hxy
      exact hxf.2 (hx0 ▸ hzero))
    have hnorm : NormedSpace.normalize x = NormedSpace.normalize y := by
      rw [hxy, NormedSpace.normalize_smul_of_pos hrpos]
    have hxeq : x = y := hQ.bNb hzero hxf (hd hy) hnorm
    exact hxeq.symm ▸ hy
  · intro x hx
    exact ⟨subset_convexJoin_right (singleton_nonempty (0 : E)) hx, hd hx⟩
theorem Convex.abQJ {Q d e : Set E}
    (hQ : Convex ℝ Q) (hzero : (0 : E) ∈ interior Q)
    (hd : d ⊆ frontier Q) (he : e ⊆ frontier Q) (hne : (d ∩ e).Nonempty) :
    convexJoin ℝ {0} d ∩ convexJoin ℝ {0} e = convexJoin ℝ {0} (d ∩ e) := by
  apply Subset.antisymm
  · rintro x ⟨hxd, hxe⟩
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact (aTU _ _).mpr
        ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    obtain ⟨y, hy, r, hr, hxy⟩ := (aTU d x).mp hxd
    obtain ⟨z, hz, t, ht, hxz⟩ := (aTU e x).mp hxe
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (by
      intro heq
      exact hx0 (by simpa only [← heq, zero_smul] using hxy))
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
      intro heq
      exact hx0 (by simpa only [← heq, zero_smul] using hxz))
    have hyz : y = z := hQ.bNb hzero (hd hy) (he hz) (by
      have hh := congrArg (NormedSpace.normalize : E → E) (hxy.symm.trans hxz)
      rwa [NormedSpace.normalize_smul_of_pos hrpos,
        NormedSpace.normalize_smul_of_pos htpos] at hh)
    exact (aTU _ _).mpr ⟨y, ⟨hy, hyz.symm ▸ hz⟩, r, hr, hxy⟩
  · exact fun _ hx => ⟨convexJoin_mono_right inter_subset_left hx,
      convexJoin_mono_right inter_subset_right hx⟩
theorem IsCompact.rlC {Q : Set E} (hQ : Qf Q)
    (hcv : Convex ℝ Q) (hzero : (0 : E) ∈ interior Q)
    (hne : (frontier Q).Nonempty) : convexJoin ℝ {0} (frontier Q) = Q := by
  apply Subset.antisymm
  · exact convexJoin_subset (singleton_subset_iff.mpr (interior_subset hzero))
      hQ.isClosed.frontier_subset hcv
  · intro x hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact (aTU _ _).mpr
        ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨y, hy, r, hr, hxy⟩ := hQ.fxN hcv hzero hx hx0
      exact (aTU _ _).mpr ⟨y, hy, r, ⟨hr.1.le, hr.2⟩, hxy⟩
end
section
open Set Geometry
namespace Homeomorph
theorem f8.nl2 {E F : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    {s : Set E} {t : Set F} {e : frontier s ≃ₜ frontier t} (he : e.f8)
    (hs : Qf s) (ht : Qf t) (hscv : Convex ℝ s) (diB : Convex ℝ t)
    (hsne : (interior s).Nonempty) (htne : (interior t).Nonempty) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : frontier s, H ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨e x, ht.isClosed.frontier_subset (e x).property⟩) ∧
      (∀ x : s, (x : E) ∈ frontier s ↔ (H x : F) ∈ frontier t) := by
  obtain ⟨p, hp⟩ := hsne
  obtain ⟨q, hq⟩ := htne
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  let b : F ≃ᴬ[ℝ] F := ContinuousAffineEquiv.constVAdd ℝ F (-q)
  have ha0 : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have hb0 : b q = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hsa : Qf (a '' s) := hs.image a.continuous
  have htb : Qf (b '' t) := ht.image b.continuous
  have hcva : Convex ℝ (a '' s) := hscv.affine_image a.toAffineEquiv.toAffineMap
  have hcvb : Convex ℝ (b '' t) := diB.affine_image b.toAffineEquiv.toAffineMap
  have hza : (0 : E) ∈ interior (a '' s) := by
    change (0 : E) ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hp, ha0⟩
  have hzb : (0 : F) ∈ interior (b '' t) := by
    change (0 : F) ∈ interior (b.toHomeomorph '' t)
    rw [← b.toHomeomorph.image_interior]
    exact ⟨q, hq, hb0⟩
  have hfa : a '' frontier s = frontier (a '' s) := a.toHomeomorph.image_frontier s
  have hfb : b '' frontier t = frontier (b '' t) := b.toHomeomorph.image_frontier t
  let d := (a.toHomeomorph.image (frontier s)).symm.trans
    (e.trans (b.toHomeomorph.image (frontier t)))
  let d' := (Homeomorph.setCongr hfa.symm).trans (d.trans (Homeomorph.setCongr hfb))
  have hd : d'.f8 := (he.f7n a b).setCongr hfa hfb
  obtain ⟨H, hH, hHe⟩ := hd.ac1v hsa htb hcva hcvb hza hzb
  let G := (a.toHomeomorph.image s).trans (H.trans (b.toHomeomorph.image t).symm)
  have hG (x : s) : (G x : F) = b.symm (H ⟨a x, mem_image_of_mem a x.property⟩) := rfl
  obtain ⟨f, hf, hHf⟩ := hH
  have hdomain : a.symm '' (a '' s) = s := by simp
  have hPL : G.f8 := by
    refine ⟨b.symm ∘ (f ∘ a), ?_, ?_⟩
    · have h := (hf.b72 a).postcomp b.symm.toContinuousAffineMap
      rwa [hdomain] at h
    · intro x
      rw [hG, hHf]
      rfl
  have fq (x : frontier s) : G ⟨x, hs.isClosed.frontier_subset x.property⟩ =
      ⟨e x, ht.isClosed.frontier_subset (e x).property⟩ := by
    have hx : a x ∈ frontier (a '' s) := hfa ▸ mem_image_of_mem a x.property
    have h := congrArg (fun y : b '' t => (y : F)) (hHe ⟨a x, hx⟩)
    have aSG : (d' ⟨a x, hx⟩ : F) = b (e x) := by
      change b (e ⟨a.symm (a x), _⟩) = b (e x)
      apply congrArg b
      apply congrArg (fun z : frontier s => (e z : F))
      exact Subtype.ext (a.symm_apply_apply x)
    apply Subtype.ext
    rw [hG, h, aSG, b.symm_apply_apply]
  exact ⟨G, hPL, fq, G.aH0 e
    hs.isClosed.frontier_subset ht.isClosed.frontier_subset fq⟩
end Homeomorph
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
open PoincareMT.Proofs.M02.Topology
variable {E : Type*} [Qa E] [Qb ℝ E] [Qi E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
theorem ac3d {p : E} (hp : {p} ∈ K.faces)
    [Fintype (K.link p).faces] :
    ((K.aK3 c hc).link p).space =
      range (a3o (K.link p).faces
        (fun s => c ⟨insert p s.val, s.property.2.2⟩)) := by
  classical
  ext x
  rw [eZm]
  simp only [← Finset.coe_image]
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hchain, rfl⟩ := (K.rNK c hc hp f).mp hf
    exact ⟨a, ha, hchain, hxf⟩
  · rintro ⟨a, ha, hchain, hx⟩
    exact convexHull_subset_space
      ((K.rNK c hc hp _).mpr ⟨a, ha, hchain, rfl⟩) hx
theorem rNE {p : E} (hp : {p} ∈ K.faces)
    (hconn : IsConnected (K.link p).space) :
    IsConnected ((K.aK3 c hc).link p).space := by
  classical
  let : Fintype (K.link p).faces :=
    (bGT (Set.toFinite K.faces) p).fintype
  let cL : (K.link p).faces → E := fun s => c ⟨s.val, s.property.1⟩
  have hcL : ∀ s : (K.link p).faces, ∃ w : E → ℝ,
      (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
        (∑ v ∈ s.val, w v • v) = cL s := fun s => hc ⟨s.val, s.property.1⟩
  let : Qm (aJm (K.link p).faces).space :=
    isConnected_iff_connectedSpace.mp
      ((K.link p).acIN cL hcL hconn)
  rw [K.ac3d c hc hp]
  exact isConnected_range (a3o (K.link p).faces _).continuous
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
structure aml (S : Set E) (A : E →ᵃ[ℝ] ℝ) (q : E) (β : ℝ) where
  anr : 0 < β
  cWE : q ∈ S
  cpV : A q = 0
  upper : E → ℝ
  collar : Set E
  residual : Set E
  b3I : SimplicialComplex ℝ E
  chart : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
    p.2 ∈ Icc 0 (upper p.1)} ≃ₜ collar
  bG9 : chart.f8
  cpW : b3I.faces.Finite
  cpX : b3I.space = residual
  cover : collar ∪ residual = S ∩ {x | A x ∈ Icc 0 β}
  cWF : residual ∩ {x | A x = 0} ⊆ {q}
  avx_contact : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (upper p.1)},
    (chart p : E) ∈ residual ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1
  cE1 : fF upper (S ∩ {x | A x = 0})
  bzr : ∀ x ∈ S ∩ {x | A x = 0}, upper x ∈ Icc 0 β
  cpY : upper q = 0
  bVb : ∀ x ∈ S ∩ {x | A x = 0}, x ≠ q → 0 < upper x
  height : ∀ p, A (chart p) = (p : E × ℝ).2
  bottom : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (upper p.1)},
    (p : E × ℝ).2 = 0 → (chart p : E) = (p : E × ℝ).1
  du4 : S ∩ {x | A x = 0} ⊆ collar
def gbO.toCollarSlab {S : Set E} {A : E →ᵃ[ℝ] ℝ}
    {q : E} {β : ℝ} (M : gbO S A q β) :
    aml S A q β where
  anr := M.anr
  cWE := M.cWE
  cpV := M.cpV
  upper := M.upper
  collar := M.collar
  residual := M.residual
  b3I := M.b3I
  chart := M.chart
  bG9 := M.bG9
  cpW := M.cpW
  cpX := M.cpX
  cover := M.cover
  cWF := M.cWF
  avx_contact := M.avx_contact
  cE1 := M.cE1
  bzr := M.bzr
  cpY := M.cpY
  bVb := M.bVb
  height := M.height
  bottom := M.bottom
  du4 := M.du4
theorem aml.i3T {S : Set E} {A : E →ᵃ[ℝ] ℝ}
    {q : E} {β : ℝ} (M : aml S A q β)
    (p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)}) (hp : (p : E × ℝ).1 = q) :
    (M.chart p : E) = q := by
  have hz : (p : E × ℝ).2 = 0 := by
    apply le_antisymm _ p.property.2.1
    simpa only [hp, M.cpY] using p.property.2.2
  exact (M.bottom p hz).trans hp
theorem aml.rGP {S : Set E} {A : E →ᵃ[ℝ] ℝ}
    {q : E} {β : ℝ} (M : aml S A q β) : q ∈ M.residual := by
  let p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)} :=
    ⟨(q, 0), ⟨M.cWE, M.cpV⟩, le_rfl, M.cpY.symm.le⟩
  have hp : (M.chart p : E) = q := M.i3T p rfl
  have hmem : (M.chart p : E) ∈ M.residual :=
    (M.avx_contact p).mpr M.cpY.symm
  rw [hp] at hmem
  exact hmem
end Geometry
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qd E]
theorem acR7
    {B T d b : Set E} {upper g A : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ T = b) (H : E ≃ₜ E)
    {t c : ℝ} (L : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} → E)
    (hLp : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 = (x : E) ∧ L x = H (C p) ∧
      (t * g x = c ↔ (p : E × ℝ).2 = 0)) :
    ∀ x, L x ∈ H '' d ↔ (x : E) ∈ b ∧ t * g x = c := by
  intro x
  obtain ⟨p, aVK, anH, dvN⟩ := hLp x
  constructor
  · rintro ⟨y, hy, hyl⟩
    have hCp : (C p : E) = y := H.injective (anH.symm.trans hyl.symm)
    have hp0 : (p : E × ℝ).2 = 0 :=
      (ju p).symm.trans ((congrArg A hCp).trans (aiW hy))
    have hCd : (C p : E) ∈ d := hCp.symm ▸ hy
    have hCb : (C p : E) ∈ b := hcap.subset ⟨hCd, (C p).property⟩
    have nkZ : (C p : E) = (x : E) := (acR p hp0).trans aVK
    exact ⟨nkZ ▸ hCb, dvN.mpr hp0⟩
  · rintro ⟨hxb, a1i⟩
    have nkZ : (C p : E) = (x : E) := (acR p (dvN.mp a1i)).trans aVK
    rw [anH, nkZ]
    exact mem_image_of_mem H (hcap.symm.subset hxb).1
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {V E : Type*}
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem f8.kt6
    {S q : Set V} {T₀ T₁ R : Set E} {L₀ : S ≃ₜ T₀} (hL₀ : L₀.f8)
    {L₁ : S ≃ₜ T₁} (hL₁ : L₁.f8)
    (aWG : ∀ x : S, (L₀ x : E) ∈ R ↔ (x : V) ∈ q)
    (a4L : ∀ x : S, (L₁ x : E) ∈ R ↔ (x : V) ∈ q)
    (kS : ∀ x : S, (x : V) ∈ q → (L₀ x : E) = L₁ x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R) :
    ∃ F : (T₀ ∪ R : Set E) ≃ₜ (T₁ ∪ R : Set E), F.f8 ∧
      (∀ x : R, (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
      (∀ x : S, (F ⟨L₀ x, Or.inl (L₀ x).property⟩ : E) = L₁ x) ∧
      (∀ x : (T₀ ∪ R : Set E), (x : E) ∈ T₀ ↔ (F x : E) ∈ T₁) ∧
      ∀ x : (T₀ ∪ R : Set E), (x : E) ∈ R ↔ (F x : E) ∈ R := by
  let e := L₀.symm.trans L₁
  have he : e.f8 := hL₀.symm.trans hL₁
  have hR : (Homeomorph.refl R).f8 :=
    ⟨id, ⟨J, hJ, hJR, J.wY (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  have adq (x : T₀) : (x : E) ∈ R ↔ (e x : E) ∈ R := by
    have h₀ : (x : E) ∈ R ↔ (L₀.symm x : V) ∈ q := by
      simpa only [L₀.apply_symm_apply] using aWG (L₀.symm x)
    exact h₀.trans (a4L (L₀.symm x)).symm
  have hagree (x : E) (hx : x ∈ T₀) (hxR : x ∈ R) :
      (e ⟨x, hx⟩ : E) = (Homeomorph.refl R ⟨x, hxR⟩ : E) := by
    have h₀ : (L₀ (L₀.symm ⟨x, hx⟩) : E) = x :=
      congrArg Subtype.val (L₀.apply_symm_apply _)
    have hq : (L₀.symm ⟨x, hx⟩ : V) ∈ q :=
      (aWG _).mp (h₀.symm ▸ hxR)
    exact (kS _ hq).symm.trans h₀
  obtain ⟨F, hF, hF₀, hFR⟩ :=
    Homeomorph.a8h e (Homeomorph.refl R) he hR adq hagree
  have aas (x : R) : F ⟨x, Or.inr x.property⟩ = ⟨x, Or.inr x.property⟩ :=
    Subtype.ext (hFR x)
  refine ⟨F, hF, hFR, ?_, ?_, ?_⟩
  · intro x
    simpa only [e, Homeomorph.trans_apply, L₀.symm_apply_apply] using hF₀ (L₀ x)
  · exact F.aH0 e subset_union_left subset_union_left
      (fun x => Subtype.ext (hF₀ x))
  · exact F.aH0 (Homeomorph.refl R)
      subset_union_right subset_union_right aas
end Homeomorph
end
section
open Set
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem acZO {d z : ℝ} (hd : 0 < d) (hdp : d < p)
    (hz : z ∈ Ioo 0 p) :
    (z : Qh p) ∈ ((↑) : ℝ → Qh p) '' Ioo (-d) d ↔
      z < d ∨ p - d < z := by
  have hzI : z ∈ Ico 0 (0 + p) := ⟨hz.1.le, by simpa only [zero_add] using hz.2⟩
  constructor
  · rintro ⟨t, ht, he⟩
    by_cases ht0 : 0 ≤ t
    · have htI : t ∈ Ico 0 (0 + p) := ⟨ht0, by linarith [ht.2]⟩
      have htz := (coe_eq_coe_iff_of_mem_Ico htI hzI).mp he
      exact Or.inl (htz ▸ ht.2)
    · have htpI : t + p ∈ Ico 0 (0 + p) := by
        constructor <;> linarith [ht.1]
      have hcoe : ((t + p : ℝ) : Qh p) = (t : Qh p) := by
        rw [coe_add, coe_period, add_zero]
      have htz := (coe_eq_coe_iff_of_mem_Ico htpI hzI).mp (hcoe.trans he)
      exact Or.inr (by linarith [ht.1])
  · rintro (kb3 | mDy)
    · exact ⟨z, ⟨by linarith [hz.1], kb3⟩, rfl⟩
    · refine ⟨z - p, ⟨by linarith, by linarith [hz.2]⟩, ?_⟩
      rw [coe_sub, coe_period, sub_zero]
theorem i4X {d s : ℝ} (hd : 0 < d) (a8Z : d < p / 2)
    (hs : s ∈ Ioo (-p / 2) (p / 2)) :
    ((p / 2 + s : ℝ) : Qh p) ∈
      ((↑) : ℝ → Qh p) '' Ioo (-d) d ↔ p / 2 - d < |s| := by
  have hp : 0 < p := Fact.out
  rw [acZO p hd (by linarith) (by constructor <;> linarith [hs.1, hs.2])]
  constructor
  · rintro (h | h)
    · exact lt_of_lt_of_le (by linarith : p / 2 - d < -s) (neg_le_abs s)
    · exact lt_of_lt_of_le (by linarith : p / 2 - d < s) (le_abs_self s)
  · intro h
    by_cases hs0 : 0 ≤ s
    · rw [abs_of_nonneg hs0] at h
      exact Or.inr (by linarith)
    · rw [abs_of_neg (lt_of_not_ge hs0)] at h
      exact Or.inl (by linarith)
end AddCircle
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qi E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  {ι κ : Type*} [Finite ι] [Finite κ]
theorem ac0v
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space)
    {C : Set E} (hC : IsClosed C)
    (N : ι → SimplicialComplex ℝ E) (hN : ∀ i, (N i).faces.Finite)
    (hNK : ∀ i, (N i).space ⊆ K.space)
    (f : ι → E → F) (hf : ∀ i, (N i).n9 (f i))
    (hcover : ∀ x ∈ C, ∃ i, x ∈ interior (N i).space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces) ∧
      ∀ p ∈ R.vertices, p ∈ C → ∃ i,
        (R.jZ p).space ⊆ interior (N i).space ∧
        (R.jZ p).n9 (f i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose g hg hgf _ _ using fun i =>
    ((hf i).afb (hN i)).ds8
      K hK (hNK i) isOpen_univ (subset_univ _)
  obtain ⟨T, hT, hTK, hgT⟩ := fF.f6J K hK hg
  obtain ⟨S, hS, hSK, hST⟩ := K.dgp T hK hT hTK.symm
  have hgS (i : ι) : S.n9 (g i) :=
    (hST.a50 hgT).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  let U : Option ι → Set K.space := fun i => match i with
    | none => Subtype.val ⁻¹' Cᶜ
    | some j => Subtype.val ⁻¹' interior (N j).space
  have hU (i : Option ι) : IsOpen (U i) := by
    cases i with
    | none => exact hC.isOpen_compl.preimage continuous_subtype_val
    | some i => exact isOpen_interior.preimage continuous_subtype_val
  have hUC (x : K.space) : ∃ i, x ∈ U i := by
    by_cases hx : (x : E) ∈ C
    · obtain ⟨i, hi⟩ := hcover x hx
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  obtain ⟨delta, hdelta, ac6⟩ := K.mHB hK U hU hUC
  let n := hS.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ S.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hS.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨A, hA, hAS, _, hdiam⟩ := S.gRL hS hn hdelta
  have hAK := hAS.trans hSK
  obtain ⟨R, L, hR, hRA, hL⟩ := A.b27 hA J hJ
    (fun i x hx => hAK.aaN.symm.subset (hJK i hx))
  have hRK := hRA.trans hAK
  have mHC (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ delta := by
    obtain ⟨t, ht, hst⟩ := hRA.bDU s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hdiam t ht)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpC
  have a7e : {p} ∈ R.faces := hp
  have ab8 : R.ags {p} = R.jZ p := by
    ext s
    simp only [ags, jZ, Finset.singleton_union]
  have aJo : p ∈ (R.jZ p).space := by
    apply (R.jZ p).convexHull_subset_space (s := {p})
    · exact ⟨a7e, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        using a7e⟩
    · simp
  have hpK : p ∈ K.space := hRK.aaN.subset (R.vertices_subset_space hp)
  obtain ⟨i, hi⟩ := ac6 R hRK mHC p a7e
  cases i with
  | none =>
      exact False.elim ((hi ⟨p, hpK⟩ (ab8.symm ▸ aJo)) hpC)
  | some i =>
      have hsub : (R.jZ p).space ⊆ interior (N i).space := by
        intro x hx
        have hxR : x ∈ R.space := by
          obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
          exact R.convexHull_subset_space hs.1 hxs
        exact hi ⟨x, hRK.aaN.subset hxR⟩ (ab8.symm ▸ hx)
      have hgR : R.n9 (g i) := (hRA.trans hAS).a50 (hgS i)
      refine ⟨i, hsub, ?_⟩
      exact (show (R.jZ p).n9 (g i) from
        fun s hs => hgR s hs.1).congr
          (fun x hx => hgf i (interior_subset (hsub hx)))
theorem abFj
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space)
    {C : Set E} (hC : Qf C) (hCK : C ⊆ interior K.space)
    (f : C → E → F) (U : C → Set E)
    (hf : ∀ x, k7 (f x) (U x))
    (hpoint : ∀ x : C, (x : E) ∈ U x) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces) ∧
      ∀ p ∈ R.vertices, p ∈ C → ∃ x : C,
        (R.jZ p).space ⊆ U x ∧
        (R.jZ p).n9 (f x) := by
  classical
  have hlocal (x : C) : ∃ N : SimplicialComplex ℝ E,
      N.faces.Finite ∧ (x : E) ∈ interior N.space ∧
      N.space ⊆ U x ∩ interior K.space ∧ N.n9 (f x) := by
    exact ((hf x).mono ((hf x).isOpen.inter isOpen_interior) inter_subset_left)
      x ⟨hpoint x, hCK x.property⟩
  choose N hN hxN hNU hfN using hlocal
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let V : C → Set C := fun x => Subtype.val ⁻¹' interior (N x).space
  have hV (x : C) : IsOpen (V x) := isOpen_interior.preimage continuous_subtype_val
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxN x⟩)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    K.ac0v hK J hJ hJK hC.isClosed
      (fun x : t => N x) (fun x => hN x)
      (fun x y hy => interior_subset (hNU x hy).2)
      (fun x : t => f x) (fun x => hfN x) (by
        intro x hx
        obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : C)))
        exact ⟨⟨y, hyt⟩, hy⟩)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpC
  obtain ⟨x, hsub, n8⟩ := ac6 p hp hpC
  exact ⟨x, fun y hy => (hNU x (interior_subset (hsub hy))).1, n8⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry Metric
namespace Geometry.SimplicialComplex
theorem iOP
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.n9 f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x)
    (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (psi : E →ᴬ[ℝ] ℝ) (aad : ∀ y ∈ B.space, psi y = psi x) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (w : E) (H : Qc E E),
      ell.contLinear w = 1 ∧ psi.contLinear w = 0 ∧ x ∈ H.source ∧ H x = x ∧
      H.source ⊆ interior K.space ∧ H.target ⊆ interior K.space ∧
      H ∈ jz E ∧
      (∀ y ∈ H.source, ell (H y) = f y) ∧
      (∀ y, psi (H y) = psi y) ∧ ∀ y, psi (H.symm y) = psi y := by
  classical
  obtain ⟨s, hsK, hxs, dax, V, hV, hxV, e1o⟩ :=
    K.gSk hK ⟨x, interior_subset hx⟩
  obtain ⟨sB, hsB, mJy⟩ := mem_space_iff.mp hxB
  have mJz : s ⊆ sB := dax sB (hBK hsB) mJy
  have eM9 (y : E) (hy : y ∈ s) : psi y = psi x :=
    aad y (B.convexHull_subset_space hsB (subset_convexHull ℝ _ (mJz hy)))
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have xQ : x ∈ O := by
    have hx' := hxV
    rw [← hOV] at hx'
    exact hx'
  have mJA : interior K.space ∩ O ⊆ (K.ags s).space := by
    intro y hy
    apply e1o
    refine ⟨⟨y, interior_subset hy.1⟩, ?_, rfl⟩
    rw [← hOV]
    exact hy.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hO) x ⟨hx, xQ⟩
  obtain ⟨ell, hell⟩ := hf s hsK
  have bFv (v : E) (hv : v ∈ s) : f v ≠ f x :=
    hreg v (K.down_closed hsK (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  have nW : ∃ v ∈ s, f v < f x := by
    by_contra h
    push_neg at h
    have hgen : (s : Set E) ⊆ ell ⁻¹' Ioi (f x) := by
      intro v hv
      change f x < ell v
      rw [← hell (subset_convexHull ℝ _ hv)]
      exact lt_of_le_of_ne (h v hv) (bFv v hv).symm
    have hbad : f x < ell x := convexHull_min hgen
      ((convex_Ioi (f x)).affine_preimage ell.toAffineMap) hxs
    rw [← hell hxs] at hbad
    exact (lt_irrefl (f x)) hbad
  have tW : ∃ u ∈ s, f x < f u := by
    by_contra h
    push_neg at h
    have hgen : (s : Set E) ⊆ ell ⁻¹' Iio (f x) := by
      intro u hu
      change ell u < f x
      rw [← hell (subset_convexHull ℝ _ hu)]
      exact lt_of_le_of_ne (h u hu) (bFv u hu)
    have hbad : ell x < f x := convexHull_min hgen
      ((convex_Iio (f x)).affine_preimage ell.toAffineMap) hxs
    rw [← hell hxs] at hbad
    exact (lt_irrefl (f x)) hbad
  obtain ⟨v, hvs, hv⟩ := nW
  obtain ⟨u, hus, hu⟩ := tW
  have o8 : f u - f v ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hv.trans hu))
  let w : E := (f u - f v)⁻¹ • (u - v)
  have cpe : psi.contLinear w = 0 := by
    have hlin : psi.contLinear (u - v) = psi u - psi v := by
      simpa only [vsub_eq_sub] using psi.contLinear_map_vsub u v
    dsimp only [w]
    rw [map_smul, hlin, eM9 u hus, eM9 v hvs, sub_self, smul_zero]
  have hslope (a : E →ᴬ[ℝ] ℝ) (hau : a u = f u) (hav : a v = f v) :
      a.contLinear w = 1 := by
    have hlin : a.contLinear (u - v) = a u - a v := by
      simpa only [vsub_eq_sub] using a.contLinear_map_vsub u v
    dsimp only [w]
    rw [map_smul, hlin, hau, hav]
    change (f u - f v)⁻¹ * (f u - f v) = 1
    exact inv_mul_cancel₀ o8
  let I := {t : Finset E | t ∈ K.faces ∧ s ⊆ t}
  have hI : {t : Finset E | t ∈ K.faces ∧ s ⊆ t}.Finite := hK.subset fun _ ht => ht.1
  let : Fintype I := hI.fintype
  choose A hA using fun t : I => hf t.val t.property.1
  have agh (t : I) : (A t).contLinear w = 1 := hslope (A t)
    (hA t (subset_convexHull ℝ _ (t.property.2 hus))).symm
    (hA t (subset_convexHull ℝ _ (t.property.2 hvs))).symm
  have ao3 : ∀ y ∈ ball x r, ∃ t : I, f y = A t y := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp (mJA (hball hy))
    let T : I := ⟨s ∪ t, ht.2, Finset.subset_union_left⟩
    exact ⟨T, hA T (convexHull_mono
      (show (t : Set E) ⊆ (s ∪ t : Finset E) from Finset.subset_union_right) hyt)⟩
  have hPL : k7 f (ball x r) := by
    let : Fintype K.faces := hK.fintype
    have hlocal := hf.mJB
      (locallyFinite_of_finite (fun t : K.faces => convexHull ℝ (t.val : Set E)))
    exact hlocal.mono isOpen_ball (hball.trans inter_subset_left)
  have cVn : ell.contLinear w = 1 := hslope ell
    (hell (subset_convexHull ℝ _ hus)).symm
    (hell (subset_convexHull ℝ _ hvs)).symm
  obtain ⟨H, hxH, hHx, hHB, mJC, apQ, mJD, aNc, ju⟩ :=
    OpenPartialHomeomorph.mJE hPL (convex_ball x r)
      A w agh ao3 ell cVn (mem_ball_self hr) (hell hxs)
  refine ⟨ell, w, H, cVn, cpe, hxH, hHx,
    hHB.trans (hball.trans inter_subset_left), mJC.trans (hball.trans inter_subset_left),
    apQ, ju, ?_, ?_⟩
  · intro y
    rw [mJD]
    change psi ((f y - ell y) • w +ᵥ y) = psi y
    simp only [ContinuousAffineMap.map_vadd, map_smul, cpe, smul_zero, zero_vadd]
  · intro y
    rw [aNc]
    change psi (-(f y - ell y) • w +ᵥ y) = psi y
    simp only [ContinuousAffineMap.map_vadd, map_smul, cpe, smul_zero, zero_vadd]
theorem m7K
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.n9 f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (w : E) (H : Qc E E),
      ell.contLinear w = 1 ∧ x ∈ H.source ∧ H x = x ∧
      H.source ⊆ interior K.space ∧ H.target ⊆ interior K.space ∧
      H ∈ jz E ∧
      ∀ y ∈ H.source, ell (H y) = f y := by
  obtain ⟨ell, w, H, cVn, _, hxH, hHx, hHs, hHt, apQ, ju, _, _⟩ :=
    K.iOP hK hf hx hreg K le_rfl
      (interior_subset hx) 0 (fun _ _ => rfl)
  exact ⟨ell, w, H, cVn, hxH, hHx, hHs, hHt, apQ, ju⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace wZ
noncomputable def cNd (s t : ℝ) : ℝ :=
  max 0 (t - s / 2) - max 0 (-t - s / 2)
noncomputable def coordinate (L s t : ℝ) : ℝ :=
  s + cNd s t - cNd (L - s) t
noncomputable def aZk (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (coordinate L p.1 p.2, p.2)
theorem acZ1 (L : ℝ) : Qk (aZk L) := by
  unfold aZk coordinate cNd
  fun_prop
theorem acZ2 (t : ℝ) : cNd 0 t = t := by
  dsimp [cNd]
  rcases le_total 0 t with ht | ht
  · rw [zero_div, sub_zero, sub_zero, max_eq_right ht, max_eq_left (by linarith)]
    ring
  · rw [zero_div, sub_zero, sub_zero, max_eq_left ht, max_eq_right (by linarith)]
    ring
theorem nl3 {s t : ℝ} (h : 2 * |t| ≤ s) :
    cNd s t = 0 := by
  have h₁ : t - s / 2 ≤ 0 := by linarith [le_abs_self t]
  have h₂ : -t - s / 2 ≤ 0 := by linarith [neg_le_abs t]
  simp only [cNd, max_eq_left h₁, max_eq_left h₂, sub_self]
private theorem kvP {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cNd s t = max 0 (t - s / 2) := by
  rw [cNd, max_eq_left (show -t - s / 2 ≤ 0 by linarith), sub_zero]
private theorem kvQ {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0) :
    cNd s t = -max 0 (-t - s / 2) := by
  rw [cNd, max_eq_left (show t - s / 2 ≤ 0 by linarith), zero_sub]
theorem bHg {L t : ℝ} (ht : 4 * |t| < L) :
    coordinate L 0 t = t ∧ coordinate L L t = L - t := by
  have aPA : cNd L t = 0 :=
    nl3 (by linarith [abs_nonneg t])
  simp [coordinate, acZ2, aPA]
theorem rjg {L s t : ℝ}
    (hleft : 2 * |t| ≤ s) (hright : 2 * |t| ≤ L - s) :
    coordinate L s t = s := by
  rw [coordinate, nl3 hleft, nl3 hright]
  ring
theorem acZ3 {L t a b : ℝ} (ht : 4 * |t| < L)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
    b - a ≤ 2 * (coordinate L b t - coordinate L a t) := by
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    simp only [coordinate,
      kvP ha.1 ht0,
      kvP hb.1 ht0,
      kvP (sub_nonneg.mpr ha.2) ht0,
      kvP (sub_nonneg.mpr hb.2) ht0]
    simp only [max_def]
    split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [abs_of_nonpos ht0] at ht
    simp only [coordinate,
      kvQ ha.1 ht0,
      kvQ hb.1 ht0,
      kvQ (sub_nonneg.mpr ha.2) ht0,
      kvQ (sub_nonneg.mpr hb.2) ht0]
    simp only [max_def]
    split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]
theorem gcb {L t : ℝ} (ht : 4 * |t| < L) :
    StrictMonoOn (fun s => coordinate L s t) (Icc 0 L) := by
  intro a ha b hb hab
  have h := acZ3 ht ha hb hab.le
  linarith
theorem fxE {L t : ℝ} (ht : 4 * |t| < L) :
    (fun s => coordinate L s t) '' Icc 0 L = Icc t (L - t) := by
  have hc : Qk (fun s => coordinate L s t) :=
    (continuous_fst.comp (acZ1 L)).comp
      (continuous_id.prodMk continuous_const)
  rw [hc.continuousOn.image_Icc_of_monotoneOn
    (show 0 ≤ L by linarith [abs_nonneg t]) (gcb ht).monotoneOn,
    (bHg ht).1, (bHg ht).2]
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem knC
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (s t : E →ᴬ[ℝ] ℝ) :
    fF (fun x => cNd (s x) (t x)) K.space := by
  have h₁ := (K.wY (t - (1 / 2 : ℝ) • s)).afb hK
  have h₂ := (K.wY (-t - (1 / 2 : ℝ) • s)).afb hK
  convert h₁.cdm.sub h₂.cdm using 1
  ext x
  simp [cNd, div_eq_mul_inv, mul_comm]
theorem nkH
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) (L : ℝ) :
    fF (aZk L) K.space := by
  let a : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let c : (ℝ × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (ℝ × ℝ) L - a
  have ha := (K.wY a).afb hK
  have hb := (K.wY b).afb hK
  exact ((ha.add (knC K hK a b)).sub
    (knC K hK c b)).prod_mk hb
end wZ
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E F ι : Type*} [Qd M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem aaok
    (e : ι → Qc M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (H H' : Qc M E)
    (hH : ∀ i, (e i).symm.trans H ∈ jz E)
    (hH' : ∀ i, (e i).symm.trans H' ∈ jz E) :
    H.symm.trans H' ∈ jz E := by
  letI := ChartedSpace.cwj e hcover
  letI : HasGroupoid M (jz E) :=
    ChartedSpace.rgQ e hcover _ lV
  have hmem (T : Qc M E)
      (hT : ∀ i, (e i).symm.trans T ∈ jz E) :
      T ∈ (jz E).maximalAtlas M := by
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, hT i⟩
    simpa only [trans_symm_eq_symm_trans_symm, symm_symm] using
      (jz E).symm (hT i)
  exact (jz E).compatible_of_mem_maximalAtlas (hmem H hH) (hmem H' hH')
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
theorem m6a (x : Qh p) :
    ∃ b : Bool, x ∈ (openPartialHomeomorphCoe p (if b then 0 else p / 2)).target := by
  have hp : 0 < p := Fact.out
  have ac0p : p / 2 ∈ Ico (0 : ℝ) p := by
    constructor <;> linarith
  have kF : ((p / 2 : ℝ) : Qh p) ≠ 0 := by
    intro he
    have hz := (coe_eq_zero_iff_of_mem_Ico ac0p).mp he
    linarith
  by_cases hx : x = 0
  · refine ⟨false, ?_⟩
    change x ≠ ((p / 2 : ℝ) : Qh p)
    rw [hx]
    exact kF.symm
  · refine ⟨true, ?_⟩
    change x ≠ ((0 : ℝ) : Qh p)
    simpa only [QuotientAddGroup.mk_zero] using hx
end AddCircle
end
section
open Set
namespace aDv
theorem rI2 : openSegment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
    interior (convexHull ℝ (range bQ3)) := by
  let O : Set (ℝ × ℝ) := {x | 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 - x.1 < 1}
  have ho : IsOpen O := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const))
  have hs : O ⊆ convexHull ℝ (range bQ3) := fun x hx =>
    (rIX x).mpr ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  intro x hx
  apply interior_maximal hs ho
  obtain ⟨hx0, hy, hy'⟩ := (mQR x).mp hx
  exact ⟨hy, by simpa [hx0] using hy', by simpa [hx0] using hy'⟩
private theorem acPD : frontier (convexHull ℝ (range atV)) =
    segment ℝ (0, 0) (1, 0) ∪ segment ℝ (1, 0) (0, 1) ∪ segment ℝ (0, 1) (0, 0) := by
  rw [atV.dgk ciL]
  ext x
  simp [Polygon.boundary, Polygon.edgeSet, atV, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]
private theorem acPE : frontier (convexHull ℝ (range aON)) =
    segment ℝ (0, 1) (-1, 0) ∪ segment ℝ (-1, 0) (0, 0) ∪ segment ℝ (0, 0) (0, 1) := by
  rw [aON.dgk gTW]
  ext x
  simp [Polygon.boundary, Polygon.edgeSet, aON, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]
private theorem geB : frontier (convexHull ℝ (range bQ3)) =
    segment ℝ (-1, 0) (1, 0) ∪ segment ℝ (1, 0) (0, 1) ∪ segment ℝ (0, 1) (-1, 0) := by
  rw [bQ3.dgk khU]
  ext x
  simp [Polygon.boundary, Polygon.edgeSet, bQ3, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]
private theorem nks : ((0, 0) : ℝ × ℝ) ∈ segment ℝ (-1, 0) (1, 0) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> norm_num
private theorem rI3 :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
      frontier (convexHull ℝ (range bQ3)) ∪ openSegment ℝ (0, 1) (0, 0) := by
  rw [geB, ← insert_endpoints_openSegment]
  rintro x (rfl | rfl | hx)
  · exact Or.inl (Or.inl (Or.inr (right_mem_segment ℝ _ _)))
  · exact Or.inl (Or.inl (Or.inl nks))
  · exact Or.inr hx
private theorem acPF : frontier (convexHull ℝ (range atV)) ⊆
    frontier (convexHull ℝ (range bQ3)) ∪ openSegment ℝ (0, 1) (0, 0) := by
  rw [acPD]
  rintro x ((hx | hx) | hx)
  · left
    rw [geB]
    exact Or.inl (Or.inl ((convex_segment (𝕜 := ℝ) (-1, 0) (1, 0)).segment_subset
      nks (right_mem_segment ℝ _ _) hx))
  · left
    rw [geB]
    exact Or.inl (Or.inr hx)
  · exact rI3 hx
private theorem acPG : frontier (convexHull ℝ (range aON)) ⊆
    frontier (convexHull ℝ (range bQ3)) ∪ openSegment ℝ (0, 1) (0, 0) := by
  rw [acPE]
  rintro x ((hx | hx) | hx)
  · left
    rw [geB]
    exact Or.inr hx
  · left
    rw [geB]
    exact Or.inl (Or.inl ((convex_segment (𝕜 := ℝ) (-1, 0) (1, 0)).segment_subset
      (left_mem_segment ℝ _ _) nks hx))
  · exact rI3 (by rwa [segment_symm])
theorem gTX :
    (∀ x ∈ convexHull ℝ (range atV),
      x ∈ frontier (convexHull ℝ (range bQ3)) ↔
        x ∈ frontier (convexHull ℝ (range atV)) ∧ x ∉ openSegment ℝ (0, 1) (0, 0)) ∧
    (∀ x ∈ convexHull ℝ (range aON),
      x ∈ frontier (convexHull ℝ (range bQ3)) ↔
        x ∈ frontier (convexHull ℝ (range aON)) ∧ x ∉ openSegment ℝ (0, 1) (0, 0)) := by
  have hR : convexHull ℝ (range atV) ⊆ convexHull ℝ (range bQ3) := by
    rw [← f8N]
    exact subset_union_left
  have hL : convexHull ℝ (range aON) ⊆ convexHull ℝ (range bQ3) := by
    rw [← f8N]
    exact subset_union_right
  exact ⟨fun _ hx => kuP hR acPF
    rI2 hx,
    fun _ hx => kuP hL acPG
      rI2 hx⟩
end aDv
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem iPE
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) {r : ℝ} (hr : 0 < r) :
    ∃ f : E → ℝ, fF f K.space ∧
      ∀ x ∈ K.space, f x ∈ Icc 0 r ∧ (f x = 0 ↔ x ∈ J.space) := by
  classical
  obtain ⟨R, L, hR, hRK, hL⟩ := K.b27
    hK (fun _ : Unit => J) (fun _ => hJ) (fun _ => hJK)
  let N := L ()
  have hNR : N ≤ R := (hL ()).1
  have hNJ : N.space = J.space := (hL ()).2.1
  have kL := (hL ()).2.2
  obtain ⟨f, hf, hfv⟩ := R.cMj
    (fun x => if x ∈ N.vertices then (0 : ℝ) else r)
  have hfN : N.n9 f := fun s hs => hf s (hNR hs)
  have dbS : EqOn f (fun _ => 0) N.space := by
    apply hfN.c5b
      (N.wY (ContinuousAffineMap.const ℝ E (0 : ℝ)))
    intro v hv
    change f v = 0
    simpa only [if_pos hv] using hfv (hNR hv)
  refine ⟨f, ⟨R, hR, hRK.aaN, hf⟩, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hRK.aaN.symm ▸ hx)
  obtain ⟨a, ha⟩ := hf s hs
  have hav (v : E) (hv : v ∈ s) : a v = if v ∈ N.vertices then 0 else r :=
    (ha (subset_convexHull ℝ _ hv)).symm.trans
      (hfv (R.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)))
  have hbounds (v : E) (hv : v ∈ s) : a v ∈ Icc 0 r := by
    rw [hav v hv]
    split_ifs <;> constructor <;> linarith
  have hxbound : a x ∈ Icc (0 : ℝ) r :=
    convexHull_min (fun v hv => hbounds v hv)
      (Convex.affine_preimage a.toAffineMap (convex_Icc 0 r)) hxs
  refine ⟨ha hxs ▸ hxbound, ?_⟩
  constructor
  · intro amE
    have hz := s.ciY a.toAffineMap
      (fun v hv => (hbounds v hv).1) hxs ((ha hxs).symm.trans amE)
    let t := s.filter (fun v => v ∈ N.vertices)
    have ht : (t : Set E) = (s : Set E) ∩ {v | a v = 0} := by
      ext v
      simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hv, hvN⟩
        exact ⟨hv, by rw [hav v hv, if_pos hvN]⟩
      · rintro ⟨hv, hz⟩
        refine ⟨hv, ?_⟩
        by_contra hn
        rw [hav v hv, if_neg hn] at hz
        exact hr.ne' hz
    have hxt : x ∈ convexHull ℝ (t : Set E) := ht.symm ▸ hz
    have htne : t.Nonempty := by
      by_contra hn
      have hte := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [hte, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hxt
    have htR : t ∈ R.faces := R.down_closed hs (Finset.filter_subset _ _) htne
    have htN : t ∈ N.faces := kL t htR (fun v hv => (Finset.mem_filter.mp hv).2)
    exact hNJ ▸ N.convexHull_subset_space htN hxt
  · intro hxJ
    exact dbS (hNJ.symm ▸ hxJ)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E : Type*} [Qd M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem kip
    (c : Qc M E) : c.symm.trans c ∈ jz E := by
  apply (amL _).mpr
  have hid := adV (ContinuousAffineMap.id ℝ E)
    (c.symm.trans c).open_source
  apply hid.congr
  intro x hx
  change x = c (c.symm x)
  exact (c.right_inv hx.1).symm
theorem m5o
    (c d : Qc M E)
    (hcd : c.symm.trans d ∈ jz E) (U V : Set M) :
    (c.restr U).symm.trans (d.restr V) ∈ jz E := by
  apply (amL _).mpr
  have hf := (amL _).mp hcd
  apply hf.mono ((c.restr U).symm.trans (d.restr V)).open_source
  intro x hx
  exact ⟨hx.1.1, hx.2.1⟩
theorem acTW
    (c d : Qc M E) {U V N : Set M}
    (hN : IsOpen N) (hUV : U ∩ V ⊆ N)
    (hcd : c.symm.trans (d.restr N) ∈ jz E) :
    (c.restr U).symm.trans (d.restr V) ∈ jz E := by
  apply (amL _).mpr
  have hf := (amL _).mp hcd
  apply hf.mono ((c.restr U).symm.trans (d.restr V)).open_source
  intro x hx
  refine ⟨hx.1.1, hx.2.1, ?_⟩
  rw [hN.interior_eq]
  exact hUV ⟨interior_subset hx.1.2, interior_subset hx.2.2⟩
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped Topology ContDiff
namespace Geometry.aLx
variable {E F : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]
theorem a9G.rFj
    {P : E → aLx E} {U S : Set E} (hP : a9G P U)
    (hU : IsOpen U) (hSU : S ⊆ U) (J : F →L[ℝ] E) (hJ : Function.Injective J)
    (hdim : ∀ x ∈ U,
      Module.finrank ℝ (P x).subspace + Module.finrank ℝ F = Module.finrank ℝ E)
    (A : Set E)
    (hdisjoint : ∀ L : Submodule ℝ E, L.aHD A → Disjoint J.range L)
    (adx : ∀ x ∈ S, (P x).subspace.aHD A) :
    ∃ V : Set E, IsOpen V ∧ S ⊆ V ∧ V ⊆ U ∧
      ∃ Q : E → E →L[ℝ] F, Qq ℝ ∞ Q V ∧
        (∀ x ∈ V, Function.RightInverse J (Q x) ∧ (Q x).ker = (P x).subspace ∧
          (Q x).ker.aHD A) ∧
        ∀ x ∈ V, ∀ᶠ y in 𝓝 x, y - x ∈ (Q x).ker → Q y = Q x := by
  let V : Set E := U ∩ P ⁻¹' {L : aLx E | L.subspace.aHD A}
  have hV : IsOpen V := hP.continuousOn.isOpen_inter_preimage hU (niz A)
  have hSV : S ⊆ V := fun x hx => ⟨hSU hx, adx x hx⟩
  have hcompl (x : E) (hx : x ∈ V) : IsCompl J.range (P x).subspace := by
    apply (Submodule.isCompl_iff_disjoint J.range (P x).subspace ?_).mpr
    · exact hdisjoint _ hx.2
    · have hfd : Module.finrank ℝ J.range = Module.finrank ℝ F :=
        LinearMap.finrank_range_of_inj hJ
      have hxd := hdim x hx.1
      omega
  obtain ⟨Q, hQ, hspec, aSm⟩ :=
    (hP.mono (show V ⊆ U from inter_subset_left)).acIi J hJ hcompl
  refine ⟨V, hV, hSV, inter_subset_left, Q, hQ, ?_, aSm⟩
  intro x hx
  refine ⟨(hspec x hx).1, (hspec x hx).2, ?_⟩
  rw [(hspec x hx).2]
  exact hx.2
end Geometry.aLx
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qi E]
theorem acQ8
    (K L : SimplicialComplex ℝ E) (hLK : L ≤ K) (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hrad : InjOn (NormedSpace.normalize : E → E) K.space)
    (φ : E → ℝ) (hφ : K.n9 φ) (B C : E →ₗ[ℝ] ℝ)
    (hC : K.aTV C.toAffineMap)
    (hneg : ∀ x ∈ K.vertices, φ x < 0 ↔ B x < 0)
    (hpos : ∀ x ∈ K.vertices, 0 < φ x ↔ 0 < B x)
    (hφL : EqOn φ B L.vertices) :
    ∃ (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) (f : E → E)
      (e : K.space ≃ₜ (K.cxv hlin hrad r hr).space),
      K.n9 f ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      EqOn f (fun x => r x • x) K.vertices ∧ e.f8 ∧
      (∀ x : K.space, B (e x) = φ x) ∧
      (∀ x : K.space, C (e x) = 0 ↔ C x = 0) ∧
      EqOn f id L.space := by
  obtain ⟨r, hr, f, e, hf, hef, hfv, he, ju, adH, hratio⟩ :=
    K.acQ9 hK hlin hrad φ hφ B C hC hneg hpos
  have hfL : L.n9 f := fun s hs => hf s (hLK hs)
  refine ⟨r, hr, f, e, hf, hef, hfv, he, ju, adH, ?_⟩
  apply hfL.c5b (L.wY (ContinuousAffineMap.id ℝ E))
  intro x hx
  rw [hfv (hLK hx)]
  change r x • x = x
  rw [hratio x]
  change (if B x = 0 then 1 else φ x / B x) • x = x
  by_cases hBx : B x = 0
  · rw [if_pos hBx, one_smul]
  · rw [if_neg hBx, hφL hx, div_self hBx, one_smul]
omit [FiniteDimensional ℝ E] in
theorem n9.acRa
    {F : Type*} [Qa F] [Qb ℝ F]
    {K : SimplicialComplex ℝ E}
    {hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E)}
    {hrad : InjOn (NormedSpace.normalize : E → E) K.space}
    {g : E → F} (hg : (K.aNl hlin hrad).n9 g) (hg0 : g 0 = 0)
    (T : E →ₗ[ℝ] F) {P : Set E} (hPK : P ⊆ K.space) (hbase : EqOn g T P) :
    EqOn g T (convexJoin ℝ {0} P) := by
  intro x hx
  obtain ⟨y, hy, r, hr, hxy⟩ := (aTU P x).mp hx
  rw [hxy, hg.niG hg0 y (hPK hy) r hr, hbase hy, map_smul]
end Geometry.SimplicialComplex
end
section
open Set Geometry NormedSpace
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qi E]
  [Qa F] [Qb ℝ F]
theorem n9.acIj
    {K : SimplicialComplex ℝ E} {b : E → F} (hb : K.n9 b)
    (hK : K.faces.Finite) {S : Set E} (hS : Qf S) (b3H : Convex ℝ S)
    (hS0 : (0 : E) ∈ interior S) (hKS : K.space = frontier S)
    {W : Set F} (hW : Convex ℝ W) (hbW : MapsTo b (frontier S) W)
    (a : F) (ha : a ∈ W) :
    ∃ (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
      (hrad : InjOn (normalize : E → E) K.space) (g : E → F),
      (K.aNl hlin hrad).space = S ∧
      (K.aNl hlin hrad).n9 g ∧
      fF g S ∧ g 0 = a ∧ EqOn g b (frontier S) ∧
      MapsTo g S W ∧
      ∀ u ∈ frontier S, ∀ r ∈ Icc (0 : ℝ) 1,
        g (r • u) = (1 - r) • a + r • b u := by
  classical
  let hlin := K.cLu b3H hS0 hKS.subset
  let hrad : InjOn (normalize : E → E) K.space :=
    (b3H.bNb hS0).mono hKS.subset
  let C := K.aNl hlin hrad
  have hCS : C.space = S := K.ei6 hlin hrad hS b3H hS0 hKS
  have acIk : (0 : E) ∉ K.space := by
    intro hx
    exact (hKS.subset hx).2 hS0
  let v : E → F := fun x => if x = 0 then a else b x
  obtain ⟨g, hg, hgv⟩ := C.cMj v
  have hg0 : g 0 = a := by
    rw [hgv (dJm hlin hrad)]
    simp [v]
  have hgK : K.n9 g := fun s hs => hg s (dhh hlin hrad hs)
  have hgb : EqOn g b K.space :=
    hgK.c5b hb (fun x hx => by
      rw [hgv (dhh hlin hrad hx)]
      exact if_neg (fun h : x = 0 => acIk (h ▸ K.vertices_subset_space hx)))
  have abw : fF g S :=
    hCS ▸ hg.afb (cU2 hK hlin hrad)
  have hgW : MapsTo g S W := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hCS.symm.subset hx)
    have hvW : g '' (s : Set E) ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩
      have hyv : y ∈ C.vertices := C.down_closed hs
        (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty y)
      rw [hgv hyv]
      by_cases hy0 : y = 0
      · simpa [v, hy0] using ha
      · have hyK : y ∈ K.vertices := by
          have hh := hyv
          rw [kt1] at hh
          exact hh.resolve_left hy0
        simpa [v, hy0] using hbW (hKS.subset (K.vertices_subset_space hyK))
    exact (convexHull_min hvW hW) (hg.e3n hs (Subset.refl _) hxs)
  refine ⟨hlin, hrad, g, hCS, hg, abw, hg0, hKS ▸ hgb, hgW, ?_⟩
  intro u hu r hr
  let t : F →ᴬ[ℝ] F := (ContinuousAffineEquiv.constVAdd ℝ F (-a)).toContinuousAffineMap
  have hsub : C.n9 (t ∘ g) := hg.postcomp t
  have h9M : (t ∘ g) 0 = 0 := by
    change -a + g 0 = 0
    rw [hg0, neg_add_cancel]
  have h := hsub.niG h9M u (hKS.symm.subset hu) r hr
  change -a + g (r • u) = r • (-a + g u) at h
  rw [hgb (hKS.symm.subset hu)] at h
  calc
    g (r • u) = a + r • (-a + b u) := by rw [← h]; abel
    _ = (1 - r) • a + r • b u := by module
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.acI6
    {f : E → ℝ} {S U : Set E} (hf : fF f S)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (bPz : ∀ x ∈ S ∩ Q.space, f x = 0)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ∪ Q.space ⊆ K.space)
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ g : E → ℝ, fF g K.space ∧ EqOn g f S ∧
      (∀ x, 0 ≤ g x) ∧ (∀ x ∈ Q.space, g x = 0) ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) := by
  classical
  let F : E → ℝ := S.indicator f
  have hFS : fF F S :=
    hf.congr (fun _ hx => (indicator_of_mem hx f).symm)
  have hFQ (x : E) (hx : x ∈ Q.space) : F x = 0 := by
    by_cases hxS : x ∈ S
    · exact (indicator_of_mem hxS f).trans (bPz x ⟨hxS, hx⟩)
    · exact indicator_of_notMem hxS f
  have acI7 : fF F Q.space := by
    have hc := Q.wY (ContinuousAffineMap.const ℝ E (0 : ℝ))
    exact (hc.afb hQ).congr (fun x hx => (hFQ x hx).symm)
  have hF := bJZ hFS acI7
  obtain ⟨g, hg, hgF, hgU, hgK⟩ := hF.iZn K hK hSK
    hf.isCompact (fun x _ hx => indicator_of_notMem hx f) hU hSU
  refine ⟨fun x => max 0 (g x), hg.cdm, ?_, fun x => le_max_left _ _, ?_, ?_, ?_⟩
  · intro x hx
    change max 0 (g x) = f x
    rw [hgF (Or.inl hx), show F x = f x from indicator_of_mem hx f,
      max_eq_right (hnonneg x hx)]
  · intro x hx
    change max 0 (g x) = 0
    rw [hgF (Or.inr hx), hFQ x hx, max_self]
  · intro x hx
    change max 0 (g x) = 0
    rw [hgU x hx, max_self]
  · intro x hx
    change max 0 (g x) = 0
    rw [hgK x hx, max_self]
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem acVG
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) (c : ℝ) {T : Set E} (hT : IsConnected T)
    (hTS : T ⊆ K.space ∩ {x | A x = c})
    (kO : Disjoint T (K.ge3 A c)) :
    ∃ s ∈ K.faces, s.card = 3 ∧
      T ⊆ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  have adp (x : E) (hx : x ∈ T) :=
    K.acLj hpure A
      (hTS hx) (fun h => disjoint_left.mp kO hx h)
  obtain ⟨p, hp⟩ := hT.nonempty
  obtain ⟨s, hs, hsc, hps⟩ := adp p hp
  have lU {x : E} (hx : x ∈ T) (hxs : x ∈ convexHull ℝ (s : Set E)) :
      x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    obtain ⟨u, hu, huc, hxu⟩ := adp x hx
    have hus : u ⊆ s := K.aIr hu hs hxu hxs
    have heq : u = s := Finset.eq_of_subset_of_card_le hus (by omega)
    exact heq ▸ hxu
  let F := {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ t ≠ s}
  let D := ⋃ t ∈ F, convexHull ℝ (t : Set E)
  have hF : F.Finite := hK.subset fun _ ht => ht.1
  have hD : IsClosed D :=
    (hF.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have rK4 {x : E} (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
      x ∉ D := by
    intro hxD
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxD
    have hst : s ⊆ t := K.aIr hs ht.1 hxs hxt
    exact ht.2.2 (Finset.eq_of_subset_of_card_le hst (by have := ht.2.1; omega)).symm
  have hcover : T ⊆ convexHull ℝ (s : Set E) ∪ D := by
    intro x hx
    obtain ⟨t, ht, htc, hxt⟩ := adp x hx
    by_cases hts : t = s
    · exact Or.inl (hts ▸ intrinsicInterior_subset hxt)
    · exact Or.inr (mem_iUnion₂.mpr ⟨t, ⟨ht, htc, hts⟩, intrinsicInterior_subset hxt⟩)
  have hdisj : T ∩ (convexHull ℝ (s : Set E) ∩ D) = ∅ := by
    apply Subset.antisymm ?_ (empty_subset _)
    intro x hx
    exact (rK4 (lU hx.1 hx.2.1) hx.2.2).elim
  have hsub : T ⊆ convexHull ℝ (s : Set E) :=
    ((isPreconnected_iff_subset_of_disjoint_closed.mp hT.isPreconnected)
      (convexHull ℝ (s : Set E)) D (s.finite_toSet.isClosed_convexHull ℝ)
      hD hcover hdisj).resolve_right (fun h => rK4 hps (h hp))
  exact ⟨s, hs, hsc, fun x hx => lU hx (hsub hx)⟩
end Geometry.SimplicialComplex
end
section
open Set
theorem rKQ {d : ℝ × ℝ} (hdx : 0 < d.1) (hdy : 0 < d.2) :
    openSegment ℝ (0, 0) d ⊆ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < d.1 + d.2} := by
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  change 0 < a * 0 + b * d.1 ∧ 0 < a * 0 + b * d.2 ∧
    (a * 0 + b * d.1) + (a * 0 + b * d.2) < d.1 + d.2
  simp only [mul_zero, zero_add]
  refine ⟨mul_pos hb hdx, mul_pos hb hdy, ?_⟩
  have hb1 : b < 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_right hb1 (add_pos hdx hdy)]
namespace Polygon
theorem acVc {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (i : Fin (n + 3))
    (aeH : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    (hex : ∃ j, 0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1) :
    ∃ j, j ≠ i ∧ j ≠ (finRotate (n + 3)).symm i ∧ j ≠ finRotate (n + 3) i ∧
      openSegment ℝ (P i) (P j) ⊆ P.inside := by
  let S : Set (Fin (n + 3)) := {j | 0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1}
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image S (fun k => (P k).1 + (P k).2)
    (Set.toFinite S) hex
  have hcap := P.rKD hP hinj i aeH hcenter hnext L hL hdir
    (add_pos hj.1 hj.2.1) hj.2.2 (by
      intro k hk
      have hks : k ∈ S := ⟨hk.1, hk.2.1, hk.2.2.le.trans hj.2.2⟩
      exact (not_le_of_gt hk.2.2) (hmin k hks))
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro hji
    have hx := hj.1
    rw [hji, hcenter] at hx
    exact lt_irrefl 0 hx
  · intro hji
    have hy := hj.2.1
    rw [hji, aeH] at hy
    exact lt_irrefl 0 hy
  · intro hji
    have hx := hj.1
    rw [hji, hnext] at hx
    exact lt_irrefl 0 hx
  · rw [hcenter]
    exact (rKQ hj.1 hj.2.1).trans hcap
end Polygon
end
section
open Set
namespace Polygon
theorem gVK {E : Type*} [Qa E]
    [Qb ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (P : Polygon E (n + 3)) (hP : P.vH) (hinj : Function.Injective P)
    (T : Polygon (ℝ × ℝ) 3) (hT : AffineIndependent ℝ T) :
    ∃ e : P.boundary ℝ ≃ₜ frontier (convexHull ℝ (range T)), e.f8 ∧
      ∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t, hx⟩ : ℝ × ℝ) =
          AffineMap.lineMap (T 2) (T 0) t := by
  have hR := gdE n
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨dh6 n, hR,
    hR.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let c : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨T, hT,
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  obtain ⟨A, hA⟩ := b.nlh c 0
  let a := A.toContinuousAffineEquiv
  let Q := (cdG n).aUZ A.toAffineMap
  have hQ : Q.vH := dXC _
    (rIT n) A.toAffineMap A.injective
  have hiQ : Function.Injective Q := A.injective.comp (rIU n)
  have fO : Q 0 = T 0 := by
    change A (cdG n 0) = T 0
    rw [show cdG n 0 = (0, 0) by simp [cdG]]
    exact hA 0
  have hlast : Q (Fin.last (n + 2)) = T 2 := by
    change A (cdG n (Fin.last (n + 2))) = T 2
    rw [nln]
    exact hA 2
  have aJQ : a '' convexHull ℝ (range (dh6 n)) = convexHull ℝ (range T) := by
    change A.toAffineMap '' convexHull ℝ (range (dh6 n)) = _
    rw [A.toAffineMap.image_convexHull, ← range_comp]
    have hfun : A.toAffineMap ∘ dh6 n = T := by
      funext i
      exact hA i
    rw [hfun]
  have cW : Q.boundary ℝ = frontier (convexHull ℝ (range T)) := by
    rw [bYD, rIS]
    change a.toHomeomorph '' frontier (convexHull ℝ (range (dh6 n))) = _
    rw [a.toHomeomorph.image_frontier]
    exact congrArg frontier aJQ
  obtain ⟨e, he, hp⟩ := P.q7Q Q hP hQ hinj hiQ
  let H := (Homeomorph.setCongr (rfl : P.boundary ℝ = P.boundary ℝ)).trans
    (e.trans (Homeomorph.setCongr cW))
  refine ⟨H, he.setCongr rfl cW, ?_⟩
  intro t ht hx
  change (e ⟨_, hx⟩ : ℝ × ℝ) = _
  simpa only [finRotate_last, hlast, fO] using
    hp (Fin.last (n + 2)) t ht (by simpa only [finRotate_last] using hx)
end Polygon
end
section
open Set
namespace Polygon
variable {m n : ℕ}
theorem acVk (u : Fin (m + 1) → ℝ × ℝ)
    (v : Fin (n + 1) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).cjG) (hd : (u 0).1 ≠ (v 0).1) :
    (mk (Fin.snoc u (v 0))).cjG ∧
      (mk (Fin.snoc v (u 0))).cjG := by
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [finRotate_last, Fin.snoc_last, Fin.snoc_apply_zero] using hd.symm
    | cast i =>
      have alH : finRotate ((m + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simpa only [alH, Fin.snoc_castSucc, Fin.append_left, Fin.kuD] using
        hP (i.castAdd (n + 1))
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [finRotate_last, Fin.snoc_last, Fin.snoc_apply_zero] using hd
    | cast i =>
      have alH : finRotate ((n + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simpa only [alH, Fin.snoc_castSucc, Fin.append_right, Fin.kuE] using
        hP (Fin.natAdd (m + 1) i)
theorem acVg (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (hvP : (mk (Fin.append u v)).cjG)
    (hdv : (u 0).1 ≠ (v 0).1)
    (hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside) :
    Disjoint (mk (Fin.snoc u (v 0))).inside (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.append u v)).inside =
        closure (mk (Fin.snoc u (v 0))).inside ∪ closure (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.snoc u (v 0))).inside ∩ closure (mk (Fin.snoc v (u 0))).inside =
        segment ℝ (u 0) (v 0) := by
  have ahd : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0} := by
    rintro x ⟨hx, hxb⟩
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact ((hdiagonal hx).1 hxb).elim
  have hs := i4p u v hP hinj ahd
  have hi := g0j u v hinj
  have hv := acVk u v hvP hdv
  have cW : frontier (mk (Fin.append u v)).inside = (mk (Fin.append u v)).boundary ℝ := by
    cases n <;> exact aDc _ hP hinj
  have hb : (mk (Fin.append u v)).boundary ℝ ⊆ closure (mk (Fin.append u v)).inside := by
    rw [← cW]
    exact frontier_subset_closure
  have agu (i) : (Fin.append u v) i ∈ (mk (Fin.append u v)).boundary ℝ := by
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [edgeSet, affineSegment_eq_segment]
    exact left_mem_segment ℝ _ _
  have hu : u 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_left] using agu ((0 : Fin (m + 2)).castAdd (n + 2))
  have hv0 : v 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_right] using agu (Fin.natAdd (m + 2) (0 : Fin (n + 2)))
  have hd : segment ℝ (u 0) (v 0) ⊆ closure (mk (Fin.append u v)).inside := by
    rw [← insert_endpoints_openSegment]
    exact insert_subset (hb hu) (insert_subset (hb hv0) (hdiagonal.trans subset_closure))
  have hboth : (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ ⊆
      closure (mk (Fin.append u v)).inside := by
    rw [nlf]
    exact union_subset hb hd
  have hcover : (mk (Fin.append u v)).boundary ℝ ⊆
      (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ := by
    rw [nlf]
    exact subset_union_left
  have asY :
      Disjoint (mk (Fin.snoc u (v 0))).inside (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.append u v)).inside =
        closure (mk (Fin.snoc u (v 0))).inside ∪ closure (mk (Fin.snoc v (u 0))).inside := by
    cases n <;>
      exact rKA _ _ _ hP hinj hvP hs.1 hi.1 hv.1 hs.2 hi.2 hv.2
        (fun _ hx => hboth (Or.inl hx)) (fun _ hx => hboth (Or.inr hx)) hcover
        (acUz u v)
  refine ⟨asY.1, asY.2, ?_⟩
  rw [mXH _ _ hs.1 hi.1 hs.2 hi.2 asY.1]
  exact acVl u v hP hinj ahd
end Polygon
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem acJ0
    {E F : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hJ : J.faces.Finite)
    {f : E → F} (hf : Qj f K.space) (hfJ : MapsTo f K.space J.space)
    {S : Set E} (hSK : S ⊆ K.space) (hfS : fF f S)
    {B : Set E} (hB : Qf B) (hBK : B ⊆ K.space)
    {V : Set F} (hV : IsOpen V) (hfV : MapsTo f B V) :
    ∃ g : E → F, fF g K.space ∧ EqOn g f S ∧
      MapsTo g K.space J.space ∧
      ∃ H : C(I × K.space, F), (∀ z, H z ∈ J.space) ∧
        (∀ x : K.space, H (0, x) = f x) ∧
        (∀ x : K.space, H (1, x) = g x) ∧
        (∀ (t : I) (x : K.space), (x : E) ∈ S → H (t, x) = f x) ∧
        ∀ (t : I) (x : K.space), (x : E) ∈ B → H (t, x) ∈ V := by
  obtain ⟨N, r, hN, hJN, _, hr, hrJ, a2N⟩ :=
    J.niJ hJ isOpen_univ (subset_univ _)
  have hVr : IsOpen (interior N.space ∩ r ⁻¹' V) :=
    ((hr.continuousOn hN).mono interior_subset).isOpen_inter_preimage isOpen_interior hV
  have hfVr : MapsTo f B (interior N.space ∩ r ⁻¹' V) := by
    intro x hx
    refine ⟨hJN (hfJ (hBK hx)), ?_⟩
    change r (f x) ∈ V
    rw [a2N (hfJ (hBK hx))]
    exact hfV hx
  obtain ⟨a, ha, haS, ahG, adh⟩ :=
    K.q4w hK hf hSK hfS
      isOpen_interior (fun _ hx => hJN (hfJ hx)) hB hBK hVr hfVr
  have haN : MapsTo a K.space N.space := fun x hx =>
    interior_subset (ahG x hx (right_mem_segment ℝ (f x) (a x)))
  let g := r ∘ a
  have hg : fF g K.space :=
    (hr.afb hN).comp ha haN
  have hgS : EqOn g f S := by
    intro x hx
    change r (a x) = f x
    rw [haS hx]
    exact a2N (hfJ (hSK hx))
  let T : I × K.space → F := fun z =>
    (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • a z.2
  have ht : Qk (fun z : I × K.space => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hfc : Qk (fun z : I × K.space => f z.2) :=
    (hf.comp_continuous continuous_subtype_val (fun x => x.property)).comp continuous_snd
  have hac : Qk (fun z : I × K.space => a z.2) :=
    (ha.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)).comp
      continuous_snd
  have hT : Qk T := ((continuous_const.sub ht).smul hfc).add (ht.smul hac)
  have rLD (z : I × K.space) : T z ∈ segment ℝ (f z.2) (a z.2) :=
    ⟨1 - (z.1 : ℝ), (z.1 : ℝ), sub_nonneg.mpr z.1.property.2,
      z.1.property.1, sub_add_cancel 1 (z.1 : ℝ), rfl⟩
  have hTN (z : I × K.space) : T z ∈ N.space :=
    interior_subset (ahG z.2 z.2.property (rLD z))
  let H : C(I × K.space, F) :=
    ⟨r ∘ T, (hr.continuousOn hN).comp_continuous hT hTN⟩
  refine ⟨g, hg, hgS, hrJ.comp haN, H, fun z => hrJ (hTN z), ?_, ?_, ?_, ?_⟩
  · intro x
    change r ((1 - (0 : ℝ)) • f x + 0 • a x) = f x
    simpa only [sub_zero, one_smul, zero_smul, add_zero, id_eq] using a2N (hfJ x.property)
  · intro x
    change r ((1 - (1 : ℝ)) • f x + 1 • a x) = r (a x)
    simp only [sub_self, zero_smul, one_smul, zero_add]
  · intro t x hx
    change r ((1 - (t : ℝ)) • f x + (t : ℝ) • a x) = f x
    rw [haS hx, ← add_smul, sub_add_cancel, one_smul]
    exact a2N (hfJ x.property)
  · intro t x hx
    exact (adh x hx (rLD (t, x))).2
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acWK
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hJK : J ≤ K) {S : Set E} (hS : IsClosed S)
    (hreg : closure (interior S) = S) (hSK : S ⊆ K.space)
    (cW : J.space = frontier S) :
    ∃ L : SimplicialComplex ℝ E, L ≤ K ∧ J ≤ L ∧ L.space = S := by
  classical
  let L : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ S}
      indep := fun hs => K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hLK : L ≤ K := fun _ hs => hs.1
  have hLS : L.space ⊆ S := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  have hJL : J ≤ L := by
    intro s hs
    refine ⟨hJK hs, ?_⟩
    intro x hx
    exact hS.frontier_subset (cW ▸ J.convexHull_subset_space hs hx)
  have hfi : frontier (interior S) = frontier S := by
    simp only [frontier, interior_interior, hreg, hS.closure_eq]
  have lU : interior S ⊆ L.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := K.aYl hK
      (hSK (interior_subset hx))
    have hdis : Disjoint (frontier (interior S))
        (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) := by
      rw [hfi]
      apply disjoint_left.mpr
      intro y hy hyi
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp (cW.symm ▸ hy)
      have hst := K.aIr hs (hJK ht) hyi hyt
      have ag8 : x ∈ frontier S := cW ▸
        J.convexHull_subset_space ht (convexHull_mono hst (intrinsicInterior_subset hxs))
      exact ag8.2 hx
    have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ interior S :=
      (convex_convexHull ℝ (s : Set E)).intrinsicInterior.isPreconnected
        |>.aTT isOpen_interior hdis ⟨x, hxs, hx⟩
    have n8 : convexHull ℝ (s : Set E) ⊆ S :=
      (convex_convexHull ℝ (s : Set E)).e0X.trans
        (closure_minimal (hrel.trans interior_subset) hS)
    exact mem_space_iff.mpr ⟨s, ⟨hs, n8⟩, intrinsicInterior_subset hxs⟩
  have hclosed : IsClosed L.space := (L.adC (hK.subset hLK)).isClosed
  refine ⟨L, hLK, hJL, hLS.antisymm ?_⟩
  rw [← hreg]
  exact closure_minimal lU hclosed
theorem q80
    {S : Set E} (hS : Qf S) (hreg : closure (interior S) = S)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (cW : J.space = frontier S) :
    ∃ K L : SimplicialComplex ℝ E, K.faces.Finite ∧ L ≤ K ∧
      K.space = S ∧ L.space = frontier S := by
  obtain ⟨T, hT, hST, _⟩ :=
    a3s hS isOpen_univ (subset_univ S)
  have hJT : J.space ⊆ T.space := by
    rw [cW]
    exact hS.isClosed.frontier_subset.trans (hST.trans interior_subset)
  obtain ⟨R, L, hR, hRT, hLR, hLJ⟩ :=
    T.eCd J hT hJ hJT
  obtain ⟨K, hKR, hLK, hKS⟩ := R.acWK L hR hLR
    hS.isClosed hreg
    ((hST.trans interior_subset).trans hRT.aaN.symm.subset)
    (hLJ.trans cW)
  exact ⟨K, L, hR.subset hKR, hLK, hKS, hLJ.trans cW⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E G F ι : Type*} [Qd M] [T2Space M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
  [Qa F] [Qb ℝ F]
theorem acQJ
    (e : ι → Qc M E)
    {g : M → G} (hg : Qk g)
    (abw : ∀ i, k7 (g ∘ (e i).symm) (e i).target)
    (K : SimplicialComplex ℝ G) {C : Set M} (hC : Qf C)
    (hgK : MapsTo g C K.space)
    {f : G → F} (hf : fF f K.space)
    {P : Set G} (hP : IsClosed P)
    (hfzero : ∀ y ∈ K.space, y ∉ P → f y = 0)
    (lU : ∀ x ∈ C, g x ∈ P → x ∈ interior C) :
    ∃ (z : M → F) (Q : Set M), Qf Q ∧ Q ⊆ interior C ∧
      Qk z ∧ EqOn z (f ∘ g) C ∧ (∀ x, x ∉ Q → z x = 0) ∧
      ∀ i, k7 (z ∘ (e i).symm) (e i).target := by
  classical
  let Q : Set M := C ∩ g ⁻¹' P
  have hQ : Qf Q := hC.inter_right (hP.preimage hg)
  have hQC : Q ⊆ interior C := fun x hx => lU x hx.1 hx.2
  let z : M → F := C.indicator (f ∘ g)
  have nlL (x : M) (hx : x ∈ C) : z x = f (g x) := indicator_of_mem hx _
  have cv8 (x : M) (hx : x ∉ Q) : z x = 0 := by
    by_cases hxC : x ∈ C
    · rw [nlL x hxC]
      exact hfzero (g x) (hgK hxC) (fun hxP => hx ⟨hxC, hxP⟩)
    · exact indicator_of_notMem hxC _
  have hz : Qk z := by
    apply continuous_indicator
    · intro x hx
      have hxC : x ∈ C := hC.isClosed.closure_subset hx.1
      exact hfzero (g x) (hgK hxC) (fun hxP => hx.2 (lU x hxC hxP))
    · rw [hC.isClosed.closure_eq]
      exact hf.continuousOn.comp hg.continuousOn hgK
  obtain ⟨a, V, hV, hKV, ha, haf⟩ := hf.dYf
  refine ⟨z, Q, hQ, hQC, hz, fun x hx => nlL x hx, cv8, ?_⟩
  intro i
  let U : Set E := (e i).target ∩ (e i).symm ⁻¹' interior C
  have hU : IsOpen U := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target isOpen_interior
  have f52 : U ⊆ (e i).target ∩ (g ∘ (e i).symm) ⁻¹' V :=
    fun y hy => ⟨hy.1, hKV (hgK (interior_subset hy.2))⟩
  have hzU : k7 (z ∘ (e i).symm) U := by
    apply ((ha.comp (abw i)).mono hU f52).congr
    intro y hy
    change a (g ((e i).symm y)) = z ((e i).symm y)
    rw [nlL _ (interior_subset hy.2)]
    exact haf (hgK (interior_subset hy.2))
  let W : Set E := (e i).target ∩ (e i).symm ⁻¹' Qᶜ
  have hW : IsOpen W := (e i).symm.continuousOn.isOpen_inter_preimage
    (e i).open_target hQ.isClosed.isOpen_compl
  have hzW : k7 (z ∘ (e i).symm) W := by
    apply (adV (ContinuousAffineMap.const ℝ E (0 : F)) hW).congr
    intro y hy
    exact (cv8 ((e i).symm y) hy.2).symm
  apply k7.locality
  intro y hy
  by_cases hyC : (e i).symm y ∈ interior C
  · exact ⟨U, ⟨hy, hyC⟩, hzU.mono ((e i).open_target.inter hU) inter_subset_right⟩
  · exact ⟨W, ⟨hy, fun hyQ => hyC (hQC hyQ)⟩,
      hzW.mono ((e i).open_target.inter hW) inter_subset_right⟩
end OpenPartialHomeomorph
end
section
open Set
namespace ContinuousLinearMap
variable {E F T : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Qa T] [Qb ℝ T]
theorem acXZ
    (B : E →L[ℝ] F) (A : E →L[ℝ] T) {S : Set E} {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖B x - B y‖) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S ×ˢ (univ : Set T), ∀ y ∈ S ×ˢ (univ : Set T),
      d * ‖x - y‖ ≤ ‖cNe B A x - cNe B A y‖ := by
  let e := (ContinuousLinearEquiv.refl ℝ E).skewProd (ContinuousLinearEquiv.refl ℝ T) A
  let c0 : ℝ := min c 1
  have hc0 : 0 < c0 := lt_min hc one_pos
  let k : ℝ := ‖e.symm.toContinuousLinearMap‖
  have hk : 0 ≤ k := norm_nonneg _
  have hden : 0 < k + 1 := by linarith
  refine ⟨c0 / (k + 1), div_pos hc0 hden, fun x hx y hy => ?_⟩
  have hnormal : c0 * ‖x.1 - y.1‖ ≤ ‖B x.1 - B y.1‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left c 1) (norm_nonneg _)).trans
      (hb x.1 hx.1 y.1 hy.1)
  have azZ : c0 * ‖(e (x - y)).2‖ ≤ ‖(e (x - y)).2‖ := by
    exact (mul_le_mul_of_nonneg_right (min_le_right c 1) (norm_nonneg _)).trans_eq
      (one_mul _)
  have heQ : cNe B A x - cNe B A y =
      (B x.1 - B y.1, (e (x - y)).2) := by
    apply Prod.ext
    · rfl
    · change (x.2 + A x.1) - (y.2 + A y.1) = (x.2 - y.2) + A (x.1 - y.1)
      rw [map_sub]
      abel
  have hout : c0 * ‖e (x - y)‖ ≤
      ‖cNe B A x - cNe B A y‖ := by
    rw [heQ, Prod.norm_def, Prod.norm_def]
    change c0 * max ‖x.1 - y.1‖ ‖(e (x - y)).2‖ ≤ _
    rw [mul_max_of_nonneg _ _ hc0.le]
    exact max_le_max hnormal azZ
  have hinv : ‖x - y‖ ≤ k * ‖e (x - y)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.toContinuousLinearMap.le_opNorm (e (x - y))
  have hi := mul_le_mul_of_nonneg_left hinv hc0.le
  have ho := mul_le_mul_of_nonneg_left hout hk
  calc
    c0 / (k + 1) * ‖x - y‖ = (c0 * ‖x - y‖) / (k + 1) := by ring
    _ ≤ ‖cNe B A x - cNe B A y‖ := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hi, ho,
        norm_nonneg (cNe B A x - cNe B A y)]
end ContinuousLinearMap
end
section
open Set
namespace ContinuousLinearMap
variable {E F T : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Qa T] [Qb ℝ T]
abbrev cjp (J : F →L[ℝ] E) (S : Set E) :=
  {B : E →L[ℝ] F // Function.RightInverse J B ∧ InjOn B S}
abbrev g0w (J : F →L[ℝ] E) (S : Set E)
    (T : Type*) [Qa T] [Qb ℝ T] :=
  {Q : (E × T) →L[ℝ] (F × T) //
    Function.RightInverse (J.prodMap (ContinuousLinearMap.id ℝ T)) Q ∧
      InjOn Q (S ×ˢ (univ : Set T))}
noncomputable def kvZ (J : F →L[ℝ] E)
    (T : Type*) [Qa T] [Qb ℝ T] :
    Submodule ℝ (E →L[ℝ] T) :=
  (J.precomp T : (E →L[ℝ] T) →L[ℝ] (F →L[ℝ] T)).ker
def rLY (J : F →L[ℝ] E) (S : Set E)
    (Q : g0w J S T) :
    cjp J S × J.kvZ T := by
  let B := (fst ℝ F T).comp (Q.val.comp (inl ℝ E T))
  let A := (snd ℝ F T).comp (Q.val.comp (inl ℝ E T))
  have zF : Q.val = cNe B A :=
    Q.val.nlW
      (nlX J Q.val Q.property.1)
  have hnorm := (rNn J B A).mp
    (zF ▸ Q.property.1)
  have hinj := (rNo B A S).mp (zF ▸ Q.property.2)
  exact (⟨B, hnorm.1, hinj⟩, ⟨A, hnorm.2⟩)
def ac2u (J : F →L[ℝ] E) (S : Set E)
    (R : cjp J S × J.kvZ T) :
    g0w J S T :=
  ⟨cNe R.1.val R.2.val,
    (rNn J R.1.val R.2.val).mpr
      ⟨R.1.property.1, R.2.property⟩,
    (rNo R.1.val R.2.val S).mpr R.1.property.2⟩
noncomputable def ac2v (J : F →L[ℝ] E) (S : Set E) :
    g0w J S T ≃ₜ
      (cjp J S × J.kvZ T) where
  toFun := rLY J S
  invFun := ac2u J S
  left_inv Q := by
    apply Subtype.ext
    exact (Q.val.nlW
      (nlX J Q.val Q.property.1)).symm
  right_inv R := by
    apply Prod.ext
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      rfl
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      change (0 : T) + R.2.val x = R.2.val x
      exact zero_add _
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (continuous_const.clm_comp
        (continuous_subtype_val.clm_comp continuous_const)).subtype_mk (fun _ => _)
    · exact (continuous_const.clm_comp
        (continuous_subtype_val.clm_comp continuous_const)).subtype_mk (fun _ => _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Qk (fun R : cjp J S × J.kvZ T =>
      cNe R.1.val R.2.val)
    exact (prodL ℝ).continuous.comp
      (((continuous_subtype_val.comp continuous_fst).clm_comp continuous_const).prodMk
        (continuous_const.add
          ((continuous_subtype_val.comp continuous_snd).clm_comp continuous_const)))
theorem acYr (J : F →L[ℝ] E) (S : Set E)
    [ContractibleSpace (cjp J S)] :
    ContractibleSpace (g0w J S T) :=
  (ac2v J S).contractibleSpace
end ContinuousLinearMap
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qi E]
  {K : SimplicialComplex ℝ E} {s : Finset E} {g : E → ℝ × E}
theorem n9.rLS (hg : K.n9 g)
    (hgv : ∀ v ∈ K.vertices, g v = if v ∈ s then 0 else (1, v))
    {x : E} (hx : x ∈ K.space) (bYz : x ∉ affineSpan ℝ (s : Set E)) :
    0 < (g x).1 := by
  have aeu (v : E) (hv : v ∈ K.vertices) : g v = 0 ∨ g v = (1, v) := by
    rw [hgv v hv]
    split_ifs <;> simp
  have hnonneg := (hg.nl0 aeu hx).1
  apply lt_of_le_of_ne hnonneg
  intro he
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hg t ht
  let A : E →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ E).toAffineMap.comp a.toAffineMap
  have hAv (v : E) (hv : v ∈ t) : A v = if v ∈ s then 0 else 1 := by
    have hvK : v ∈ K.vertices := by rw [vertices_eq]; exact mem_biUnion ht hv
    change (a v).1 = _
    rw [← ha (subset_convexHull ℝ _ hv), hgv v hvK]
    split_ifs <;> rfl
  have hAx : A x = 0 := by
    change (a x).1 = 0
    rw [← ha hxt]
    exact he.symm
  have amE := t.ciY A
    (fun v hv => by rw [hAv v hv]; split_ifs <;> norm_num) hxt hAx
  apply bYz
  apply convexHull_subset_affineSpan _ (convexHull_mono (t := (s : Set E)) ?_ amE)
  intro v hv
  by_contra hvs
  change v ∉ s at hvs
  have aom : A v = 0 := hv.2
  rw [hAv v hv.1, if_neg hvs] at aom
  exact one_ne_zero aom
theorem n9.acXw (hg : K.n9 g)
    (hgv : ∀ v ∈ K.vertices, g v = if v ∈ s then 0 else (1, v))
    {x : E} (hx : x ∈ (K.ags s).space)
    (bYz : x ∉ affineSpan ℝ (s : Set E)) :
    (g x).1⁻¹ • (g x).2 ∈ (K.aaQ s).space := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  have hxK : x ∈ K.space := K.convexHull_subset_space ht.1 hxt
  have hpos := hg.rLS hgv hxK bYz
  let b : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E (1 : ℝ)).prod (ContinuousAffineMap.id ℝ E)
  have am4 : g '' (t : Set E) ⊆ insert 0 (b '' ((t \ s : Finset E) : Set E)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hvK : v ∈ K.vertices := by rw [vertices_eq]; exact mem_biUnion ht.1 hv
    rw [hgv v hvK]
    by_cases hvs : v ∈ s
    · simp only [if_pos hvs]
      exact mem_insert 0 _
    · rw [if_neg hvs]
      exact mem_insert_of_mem _ ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvs⟩, rfl⟩
  have acYF : g x ∈ convexHull ℝ (insert 0 (b '' ((t \ s : Finset E) : Set E))) := by
    apply convexHull_mono am4
    rw [← hg.image_convexHull ht.1]
    exact ⟨x, hxt, rfl⟩
  have aLD : g x ≠ 0 := by
    intro he
    simp only [he, Prod.fst_zero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  obtain ⟨y, hy, r, hr, hgr⟩ := kt5 acYF aLD
  change y ∈ convexHull ℝ (b.toAffineMap '' ((t \ s : Finset E) : Set E)) at hy
  rw [← b.toAffineMap.image_convexHull] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  change g x = r • (1, z) at hgr
  have hfst : (g x).1 = r := by
    simpa only [Prod.smul_fst, smul_eq_mul, mul_one] using congrArg Prod.fst hgr
  have hsnd : (g x).2 = r • z := congrArg Prod.snd hgr
  rw [hfst, hsnd, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
  rcases K.rL6 s ht with he | n8
  · simp only [he, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hz
  · exact convexHull_subset_space n8 hz
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem qU0
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      K.space ∩ U = (affineSpan ℝ (s : Set E) : Set E) ∩ U := by
  classical
  let T := {t : Finset E | t ∈ K.faces ∧ t ≠ s}
  have hT : T.Finite := hK.subset fun _ ht => ht.1
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (hT.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hpD : p ∉ D := by
    intro hpD
    obtain ⟨t, ht, hpt⟩ := mem_iUnion₂.mp hpD
    exact ht.2 (hmax t ht.1 (K.aIr hs ht.1 hp hpt))
  obtain ⟨q, hq, hqp⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨O, hO, bnl⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior
      ((Subtype.val : affineSpan ℝ (convexHull ℝ (s : Set E)) → E) ⁻¹'
        convexHull ℝ (s : Set E))))
  have hpO : p ∈ O := by
    rw [← hqp]
    exact bnl.symm.subset hq
  have acXO : O ∩ (affineSpan ℝ (s : Set E) : Set E) ⊆
      convexHull ℝ (s : Set E) := by
    intro x hx
    have cEa : x ∈ (affineSpan ℝ (convexHull ℝ (s : Set E)) : Set E) := by
      rw [affineSpan_convexHull]
      exact hx.2
    have hxi : (⟨x, cEa⟩ : affineSpan ℝ (convexHull ℝ (s : Set E))) ∈
        interior ((Subtype.val : affineSpan ℝ (convexHull ℝ (s : Set E)) → E) ⁻¹'
          convexHull ℝ (s : Set E)) := bnl.subset hx.1
    have hxmem : (⟨x, cEa⟩ : affineSpan ℝ (convexHull ℝ (s : Set E))) ∈
        (Subtype.val : affineSpan ℝ (convexHull ℝ (s : Set E)) → E) ⁻¹'
          convexHull ℝ (s : Set E) := interior_subset hxi
    exact hxmem
  refine ⟨O ∩ Dᶜ, hO.inter hD.isOpen_compl, ⟨hpO, hpD⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨hxK, hxU⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxK
    have hts : t = s := by
      by_contra hts
      exact hxU.2 (mem_iUnion₂.mpr ⟨t, ⟨ht, hts⟩, hxt⟩)
    subst t
    exact ⟨convexHull_subset_affineSpan _ hxt, hxU⟩
  · rintro ⟨cEa, hxU⟩
    exact ⟨K.convexHull_subset_space hs (acXO ⟨hxU.1, cEa⟩), hxU⟩
theorem fta
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      K.space ∩ U = (affineSpan ℝ (s : Set E) : Set E) ∩ U := by
  apply K.qU0 hK hs ?_ hp
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by simpa only [hcard] using hbound t ht)).symm
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem kdx
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (q : E) :
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧
      ∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ U).Nonempty →
        q ∈ convexHull ℝ (t : Set E) := by
  let T := {t : Finset E | t ∈ K.faces ∧ q ∉ convexHull ℝ (t : Set E)}
  have hT : T.Finite := hK.subset fun _ ht => ht.1
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (hT.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hqD : q ∉ D := by
    intro hq
    obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hq
    exact ht.2 hqt
  refine ⟨Dᶜ, hD.isOpen_compl, hqD, ?_⟩
  intro t ht nZ
  by_contra hqt
  obtain ⟨p, hpt, hpD⟩ := nZ
  exact hpD (mem_iUnion₂.mpr ⟨t, ⟨ht, hqt⟩, hpt⟩)
theorem acYg
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
    {q a p : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hp : p ∈ K.space)
    (n8 : ∀ t ∈ K.faces, p ∈ convexHull ℝ (t : Set E) →
      q ∈ convexHull ℝ (t : Set E))
    (ahG : a ∈ segment ℝ q p) :
    q ∈ convexHull ℝ (s : Set E) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  obtain ⟨t, ht, hpt⟩ := K.aYl hK hp
  have hqt := n8 t ht (intrinsicInterior_subset hpt)
  have hat : a ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).segment_subset hqt (intrinsicInterior_subset hpt) ahG
  have hts : t = s := hmax t ht (K.aIr hs ht ha hat)
  exact hts ▸ ⟨hqt, hpt⟩
theorem abP0
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    {a p : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hpK : p ∈ K.space) {C : Set E} (hpC : p ∈ C)
    (dZ7 : ∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ C).Nonempty →
      (0 : E) ∈ convexHull ℝ (t : Set E))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hpa : p = ρ • a) :
    (0 : E) ∈ convexHull ℝ (s : Set E) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have hmax : ∀ t ∈ K.faces, s ⊆ t → t = s := by
    intro t ht hst
    exact (Finset.eq_of_subset_of_card_le hst
      (by simpa only [hcard] using hbound t ht)).symm
  have aLe : 0 < ρ := zero_lt_one.trans_le hρ
  have hinv : ρ⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr aLe.le, (inv_le_one₀ aLe).mpr hρ⟩
  have bgS : a = ρ⁻¹ • p := by rw [hpa, inv_smul_smul₀ aLe.ne']
  have ahG : a ∈ segment ℝ (0 : E) p := by
    rw [bgS]
    exact (convex_segment (0 : E) p).smul_mem_of_zero_mem
      (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p) hinv
  exact K.acYg hK hs hmax ha hpK
    (fun t ht hpt => dZ7 t ht ⟨p, hpt, hpC⟩) ahG
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qi E]
theorem dto (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces)
    (x : K.space) (hx : (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    (Subtype.val ⁻¹' (K.ags s).space : Set K.space) ∈ 𝓝 x := by
  classical
  let T := hfinite.toFinset.filter (fun t => ¬s ⊆ t)
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (T.finite_toSet.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxD : (x : E) ∉ D := by
    intro h
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp h
    obtain ⟨htK, hnot⟩ := Finset.mem_filter.mp ht
    exact hnot (K.aIr hs
      (hfinite.mem_toFinset.mp htK) hx hxt)
  have hnhds : (Subtype.val ⁻¹' Dᶜ : Set K.space) ∈ 𝓝 x :=
    (hD.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxD
  apply Filter.mem_of_superset hnhds
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp y.property
  have hst : s ⊆ t := by
    by_contra h
    exact hy (mem_iUnion₂.mpr ⟨t,
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr ht, h⟩, hyt⟩)
  exact convexHull_subset_space
    (show t ∈ (K.ags s).faces from
      ⟨ht, by simpa only [Finset.union_eq_right.mpr hst] using ht⟩) hyt
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
  [Qa G] [Qb ℝ G]
theorem k7.rLF
    {f : E → F} {U A : Set E} (hf : k7 f U)
    (hA : Qf A) (hAU : A ⊆ U) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      A ⊆ interior J.space ∧ J.space ⊆ U ∧ J.n9 f := by
  classical
  choose L hL hxL hLU hfL using fun x : A => hf x (hAU x.property)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun x : A => interior (L x).space)
    (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxL ⟨x, hx⟩⟩)
  obtain ⟨J, hJ, hJs, q7⟩ := SimplicialComplex.bcW
    (fun x : t => L x) (fun x => hL x)
  refine ⟨J, hJ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht hx)
    apply interior_mono (s := (L a).space) ?_ hxa
    intro y hy
    rw [hJs]
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hy⟩
  · intro x hx
    rw [hJs] at hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact hLU a hxa
  · intro s hs
    obtain ⟨a, r, hr, hsr⟩ := q7 s hs
    obtain ⟨b, hb⟩ := hfL a r hr
    exact ⟨b, hb.mono hsr⟩
theorem k7.afb
    {f : E → F} {U : Set E} (hf : k7 f U)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKU : K.space ⊆ U) :
    fF f K.space := by
  obtain ⟨J, hJ, hKJ, _, hfJ⟩ :=
    hf.rLF (K.adC hK) hKU
  exact (hfJ.afb hJ).restrict K hK
    (fun x hx => interior_subset (hKJ hx))
theorem k7.afH
    {f : F → E} {g : E → G} {S : Set F} {U : Set E}
    (hg : k7 g U) (hf : fF f S)
    (hfU : MapsTo f S U) : fF (g ∘ f) S := by
  have hA : Qf (f '' S) := hf.isCompact.image_of_continuousOn hf.continuousOn
  obtain ⟨J, hJ, hAJ, _, hgJ⟩ := hg.rLF hA
    (by rintro _ ⟨x, hx, rfl⟩; exact hfU hx)
  exact (hgJ.afb hJ).comp hf
    (fun x hx => interior_subset (hAJ (mem_image_of_mem f hx)))
end Geometry
end
section
open Set Metric Geometry
namespace OpenPartialHomeomorph
variable {E V : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
theorem aaLF
    {T : Set E} (Q Q' : Qc T V)
    {A : Set E} {C : Set V} {f : E → V} {g : V → E}
    (hf : fF f A) (hg : fF g C)
    (hQs : ∀ x ∈ Q'.source, (x : E) ∈ A)
    (hQt : Q.target ⊆ interior C)
    (hQf : ∀ x ∈ Q'.source, Q' x = f x)
    (hQg : ∀ y ∈ Q.target, (Q.symm y : E) = g y) :
    Q.symm.trans Q' ∈ jz V := by
  obtain ⟨f', U, _, hAU, hf', hff⟩ := hf.dYf
  have hg' : k7 g Q.target :=
    hg.c4Q Q.open_target hQt
  apply (amL _).mpr
  have hcomp : k7 (f' ∘ g) (Q.symm.trans Q').source := by
    apply (hf'.comp hg').mono (Q.symm.trans Q').open_source
    intro y hy
    refine ⟨hy.1, ?_⟩
    change g y ∈ U
    rw [← hQg y hy.1]
    exact hAU (hQs _ hy.2)
  apply hcomp.congr
  intro y hy
  have hy' : Q.symm y ∈ Q'.source := hy.2
  change f' (g y) = Q' (Q.symm y)
  rw [← hQg y hy.1]
  exact (hff (hQs (Q.symm y) hy')).trans (hQf (Q.symm y) hy').symm
end OpenPartialHomeomorph
end
section
open Set CategoryTheory Limits
open scoped Topology Simplicial BigOperators Classical
universe u
namespace PoincareMT.aY.qQ1
variable {E X : Type u} [Qd E] [Qd X]
  (q : E → X) (τ : E ≃ₜ E)
  (hτ : Function.Involutive τ) (hne : ∀ z, τ z ≠ z)
  (hf : ∀ a b, q a = q b ↔ a = b ∨ a = τ b)
  (hq : IsCoveringMap q) (hs : Function.Surjective q)
noncomputable def representative (x : X) : E := (hs x).choose
theorem ftr (x : X) : q (representative q hs x) = x :=
  (hs x).choose_spec
noncomputable def sheet (z : E) : ZMod 2 :=
  if z = representative q hs (q z) then 0 else 1
include hf in
theorem mHY (z : E) : q (τ z) = q z := (hf _ _).mpr (Or.inr rfl)
theorem mHZ (x : X) : sheet q hs (representative q hs x) = 0 := by
  simp [sheet, ftr]
include hτ hne hf in
theorem mH0 (z : E) : sheet q hs (τ z) = sheet q hs z + 1 := by
  classical
  have hz := (hf z (representative q hs (q z))).mp
    (ftr q hs (q z)).symm
  rw [sheet, mHY q τ hf, sheet]
  rcases hz with hz | hz
  · rw [if_pos hz, if_neg]
    · norm_num
    · intro he
      exact hne z (he.trans hz.symm)
  · have hn : z ≠ representative q hs (q z) := by
      intro he
      exact hne (representative q hs (q z)) (hz.symm.trans he)
    have ht : τ z = representative q hs (q z) :=
      (congrArg τ hz).trans (hτ _)
    rw [if_pos ht, if_neg hn]
    decide
noncomputable def bpy {x y : X} (p : Path x y) : ZMod 2 :=
  sheet q hs (hq.liftPath p.toContinuousMap (representative q hs x)
    (p.source.trans (ftr q hs x).symm) 1)
include hτ hne hf in
theorem dXV {x y : X} (p : Path x y)
    {a b : E} (L : Path a b) (hL : ∀ t, q (L t) = p t) :
    bpy q hq hs p = sheet q hs b - sheet q hs a := by
  classical
  have ha : q a = x := by simpa using hL 0
  have ha' := (hf a (representative q hs x)).mp
    (ha.trans (ftr q hs x).symm)
  rcases ha' with ha' | ha'
  · have heq : L.toContinuousMap = hq.liftPath p.toContinuousMap
        (representative q hs x) (p.source.trans (ftr q hs x).symm) :=
      (hq.eq_liftPath_iff' _).mpr ⟨funext hL, L.source.trans ha'⟩
    unfold bpy
    rw [← heq]
    change sheet q hs (L 1) = _
    rw [L.target, ha', mHZ, sub_zero]
  · let M : C(unitInterval, E) := ⟨fun t => τ (L t), τ.continuous.comp L.continuous⟩
    have hM (t) : q (M t) = p t := (mHY q τ hf _).trans (hL t)
    have hzero : M 0 = representative q hs x := by
      change τ (L 0) = _
      rw [L.source, ha', hτ]
    have heq : M = hq.liftPath p.toContinuousMap
        (representative q hs x) (p.source.trans (ftr q hs x).symm) :=
      (hq.eq_liftPath_iff' _).mpr ⟨funext hM, hzero⟩
    unfold bpy
    rw [← heq]
    change sheet q hs (τ (L 1)) = _
    rw [L.target, mH0 q τ hτ hne hf, ha',
      mH0 q τ hτ hne hf, mHZ]
    norm_num only [zero_add]
    rw [sub_eq_add_neg, show -(1 : ZMod 2) = 1 by decide]
open a2b
noncomputable def dH6
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : ZMod 2 :=
  bpy q hq hs (cVh ((TopCat.of X).toSSetObjEquiv _ s))
include hτ hne hf in
theorem mH1 {x y : X} (p : Path x y) :
    dH6 q hq hs (e1b (X := TopCat.of X) p) =
      bpy q hq hs p := by
  let L := hq.liftPath p.toContinuousMap (representative q hs x)
    (p.source.trans (ftr q hs x).symm)
  let LP : Path (representative q hs x) (L 1) :=
    ⟨L, hq.liftPath_zero _ _ _, rfl⟩
  let f := (TopCat.of X).toSSetObjEquiv _ (e1b (X := TopCat.of X) p)
  have hL (t) : q (LP t) = cVh f t := by
    change q (L t) = p (stdSimplexHomeomorphUnitInterval
      (stdSimplexHomeomorphUnitInterval.symm t))
    rw [Homeomorph.apply_symm_apply]
    exact congr_fun (hq.liftPath_lifts _ _ _) t
  exact (dXV q τ hτ hne hf hq hs (cVh f) LP hL).trans
    (by rw [mHZ, sub_zero]; rfl)
include hτ hne hf in
theorem mH2 (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    (∑ j : Fin 3, ((-1 : ℤ) ^ j.val) •
      dH6 q hq hs ((TopCat.toSSet.obj (TopCat.of X)).δ j s)) = 0 := by
  let f : C(stdSimplex ℝ (Fin 3), X) := (TopCat.of X).toSSetObjEquiv _ s
  let v : Fin 3 → stdSimplex ℝ (Fin 3) := stdSimplex.vertex
  let : ContractibleSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨v 0, (v 0).property⟩
  let : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 3)) :=
    (convex_stdSimplex ℝ (Fin 3)).locallyPathConnectedSpace
  obtain ⟨F, ⟨_, hF⟩, _⟩ := hq.existsUnique_continuousMap_lifts
    f (v 0) (representative q hs (f (v 0))) (ftr q hs _)
  let face (j : Fin 3) : C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)) :=
    ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map j.succAbove⟩
  have u6 (j : Fin 3) :
      dH6 q hq hs ((TopCat.toSSet.obj (TopCat.of X)).δ j s) =
        sheet q hs (F (v (j.succAbove 1))) - sheet q hs (F (v (j.succAbove 0))) := by
    have he : (TopCat.of X).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of X)).δ j s) = f.comp (face j) := by
      ext z
      rw [TopCat.toSSetObjEquiv_δ_apply]
      rfl
    unfold dH6
    rw [he]
    have hlift (t : unitInterval) :
        q (cVh (F.comp (face j)) t) =
          cVh (f.comp (face j)) t :=
      congr_fun hF (face j (stdSimplexHomeomorphUnitInterval.symm t))
    simpa only [ContinuousMap.comp_apply, face, ContinuousMap.coe_mk,
      stdSimplex.map_vertex] using
      dXV q τ hτ hne hf hq hs (cVh (f.comp (face j)))
        (cVh (F.comp (face j))) hlift
  simp only [u6, Fin.sum_univ_succ]
  norm_num [Fin.succAbove, show (1 : Fin 3) < 2 by decide,
    show (0 : Fin 3) < 2 by decide]
noncomputable def egy (R : ModuleCat.{u} (ZMod 2)) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).X 1 ⟶ R :=
  _root_.CategoryTheory.Limits.Sigma.desc (fun s => dH6 q hq hs s • 𝟙 R)
theorem iOd (R : ModuleCat.{u} (ZMod 2))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex s ≫
      egy q hq hs R = dH6 q hq hs s • 𝟙 R := Sigma.ι_desc _ _
include hτ hne hf in
theorem mH3 (R : ModuleCat.{u} (ZMod 2)) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).d 2 1 ≫
      egy q hq hs R = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, iOd, comp_zero]
  simp_rw [← smul_assoc]
  rw [← Finset.sum_smul, mH2 q τ hτ hne hf hq hs s, zero_smul]
noncomputable def e08 (R : ModuleCat.{u} (ZMod 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).homology R 1 ⟶ R := by
  let C := (TopCat.toSSet.obj (TopCat.of X)).chainComplex R
  have h : C.toCycles 2 1 ≫ (C.iCycles 1 ≫ egy q hq hs R) = 0 := by
    rw [← Category.assoc, HomologicalComplex.toCycles_i]
    exact mH3 q τ hτ hne hf hq hs R
  exact (C.homologyIsCokernel 2 1 (by simp)).desc
    (CokernelCofork.ofπ (C.iCycles 1 ≫ egy q hq hs R) h)
theorem mH4 (R : ModuleCat.{u} (ZMod 2)) :
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).homologyπ 1 ≫
      e08 q τ hτ hne hf hq hs R =
    ((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).iCycles 1 ≫
      egy q hq hs R := by
  unfold e08
  exact Cofork.IsColimit.π_desc
    (((TopCat.toSSet.obj (TopCat.of X)).chainComplex R).homologyIsCokernel
      2 1 (by simp))
include hτ hne hf hq hs in
theorem mH5 (R : ModuleCat.{u} (ZMod 2))
    (a : E) (L : Path a (τ a)) :
    ∃ (i : R ⟶ (TopCat.toSSet.obj (TopCat.of X)).homology R 1)
      (r : (TopCat.toSSet.obj (TopCat.of X)).homology R 1 ⟶ R), i ≫ r = 𝟙 R := by
  let p : Path (q a) (q a) :=
    ⟨⟨fun t => q (L t), hq.continuous.comp L.continuous⟩,
      congrArg q L.source, (congrArg q L.target).trans (mHY q τ hf a)⟩
  have hp : bpy q hq hs p = 1 := by
    rw [dXV q τ hτ hne hf hq hs p L (fun _ => rfl),
      mH0 q τ hτ hne hf]
    ring
  let S := TopCat.toSSet.obj (TopCat.of X)
  let C := S.chainComplex R
  have fq : S.ιChainComplex (e1b p) ≫ C.d 1 0 = 0 := by
    rw [SSet.ιChainComplex_d]
    simp [S, Fin.sum_univ_succ, qQ2, qQ3]
  let γ : R ⟶ C.cycles 1 := C.liftCycles (S.ιChainComplex (e1b p))
    0 (by simp) fq
  refine ⟨γ ≫ C.homologyπ 1, e08 q τ hτ hne hf hq hs R, ?_⟩
  rw [Category.assoc, mH4, ← Category.assoc]
  change (C.liftCycles _ _ _ _ ≫ C.iCycles 1) ≫ _ = _
  rw [HomologicalComplex.liftCycles_i, iOd,
    mH1 q τ hτ hne hf hq hs, hp, one_smul]
end PoincareMT.aY.qQ1
end
section
open Set bnj
namespace PoincareMT.aY.a2b
variable {V I : Type*} [Fintype V] [Fintype I] [Qi V] [Qi I]
def ftv (w : I → ZMod 2) : Coordinate V I → Coordinate V I → ZMod 2
  | .inr (i, a), .inr (j, b) => if i = j ∧ a ≠ b then w i else 0
  | _, _ => 0
omit [Fintype V] [Fintype I] [Qi V] in
theorem kd4 (w : I → ZMod 2) (j : Coordinate V I) :
    ftv w j j = 0 := by
  cases j with
  | inl _ => rfl
  | inr j => simp [ftv]
omit [Fintype V] [Fintype I] [Qi V] in
theorem aaAS (w : I → ZMod 2) (j k : Coordinate V I) :
    ftv w j k = ftv w k j := by
  cases j with
  | inl _ => cases k <;> rfl
  | inr j =>
    cases k with
    | inl _ => rfl
    | inr k =>
      by_cases h : j.1 = k.1
      · simp [ftv, h, ne_comm]
      · simp [ftv, h, Ne.symm h]
def e07 (ends : I → Bool → V) (w : I → ZMod 2) :
    (dHI ends).toPreAbstractSimplicialComplex.aAa where
  value := ftv w
  diagonal := kd4 w
  compose := by
    intro s hs i hi j hj k hk
    by_cases hij : i = j
    · subst j
      simp [kd4]
    by_cases hjk : j = k
    · subst k
      simp [kd4]
    by_cases hik : i = k
    · subst k
      rw [aaAS w j i, kd4]
      exact CharTwo.add_self_eq_zero _
    exact False.elim ((not_lt.mpr (aalg ends hs))
      (Finset.two_lt_card_iff.mpr ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩))
end PoincareMT.aY.a2b
namespace PreAbstractSimplicialComplex.aAa
variable {J : Type*} [Fintype J] [Qi J] {A : Qn J}
theorem qQ7 (c : A.aAa) (x : A.asf)
    {j : J} (hx : (x : J → ℝ) = Pi.single j 1) : c.bundle.indexAt x = j := by
  have hpos : 0 < (x : J → ℝ) (c.bundle.indexAt x) := c.bundle.mem_baseSet_at x
  rw [hx] at hpos
  by_contra h
  simp [Pi.single_eq_of_ne h] at hpos
theorem aaAT (c : A.aAa)
    {s : Finset J} (hs : s ∈ A.faces) {i j : J} (hi : i ∈ s) (hj : j ∈ s)
    {x y : A.asf} (p : Path x y)
    (hx : (x : J → ℝ) = Pi.single i 1) (hy : (y : J → ℝ) = Pi.single j 1)
    (hp : ∀ t, (p t : J → ℝ) ∈ aSo s) : c.bpy p = c.value i j := by
  obtain ⟨L, hL⟩ := c.mIj hs hi hj 0 p hp
  have h := c.dXV p L hL
  have hstart : c.cEh ((c.bundle.localTriv i).toOpenPartialHomeomorph.symm (x, 0)) = 0 := by
    change 0 + c.value i (c.bundle.indexAt x) = 0
    rw [c.qQ7 x hx, c.diagonal, add_zero]
  have j6 : c.cEh
      ((c.bundle.localTriv j).toOpenPartialHomeomorph.symm (y, 0 + c.value i j)) = c.value i j := by
    change (0 + c.value i j) + c.value j (c.bundle.indexAt y) = c.value i j
    rw [c.qQ7 y hy, c.diagonal, add_zero, zero_add]
  rw [h, j6, hstart, sub_zero]
end PreAbstractSimplicialComplex.aAa
namespace PoincareMT.aY.a2b
variable {V I : Type*} [Fintype V] [Fintype I] [Qi V] [Qi I]
noncomputable def iOa (ends : I → Bool → V) (i : I) :=
  (edgePath ends i).map (f5y ends).continuous
theorem mIk (ends : I → Bool → V) (w : I → ZMod 2)
    {s : Finset (Coordinate V I)} (hs : s ∈ (dHI ends).faces)
    {j k : Coordinate V I} (hj : j ∈ s) (hk : k ∈ s)
    (a b : carrier ends) (ha : (a : Ambient V I) = Pi.single j 1)
    (hb : (b : Ambient V I) = Pi.single k 1)
    (acW : segment ℝ (a : Ambient V I) (b : Ambient V I) ⊆ carrier ends) :
    (e07 ends w).bpy
      ((Path.cU9 _ a b acW).map (f5y ends).continuous) =
        (e07 ends w).value j k := by
  apply (e07 ends w).aaAT hs hj hk _ ha hb
  intro t
  change (Path.cU9 _ a b acW t : Ambient V I) ∈ aSo s
  exact Path.f6S (e1c s) a b acW
    (ha ▸ dHJ hj) (hb ▸ dHJ hk) t
theorem aazL (ends : I → Bool → V) (w : I → ZMod 2) (i : I) :
    (e07 ends w).bpy (iOa ends i) = w i := by
  simp only [iOa, edgePath, Path.map_trans,
    PreAbstractSimplicialComplex.aAa.mHX]
  rw [mIk ends w (qLn ends i false)
      (by simp) (by simp) _ _ rfl rfl,
    mIk ends w (aalh ends i)
      (by simp) (by simp) _ _ rfl rfl,
    mIk ends w (qLn ends i true)
      (by simp) (by simp) _ _ rfl rfl]
  simp [e07, ftv]
end PoincareMT.aY.a2b
end
section
open Set
namespace PoincareMT.aY
def dXr := {t : unitInterval | (t : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < t}
noncomputable def ds4 (t : dXr) : unitInterval :=
  if (t.val : ℝ) < 1 / 2 then 0 else 1
theorem aalJ : Qk ds4 := by
  have hc : Qk (fun t : dXr => (t.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hne (t : dXr) : (t.val : ℝ) ≠ 1 / 2 := by
    rcases t.property with h | h <;> linarith
  have he : {t : dXr | (t.val : ℝ) < 1 / 2}ᶜ =
      {t | (1 / 2 : ℝ) < t.val} := by
    ext t
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    exact le_iff_lt_or_eq.trans (or_iff_left (Ne.symm (hne t)))
  have hcl : Qt {t : dXr | (t.val : ℝ) < 1 / 2} :=
    ⟨isOpen_compl_iff.mp (he ▸ isOpen_lt continuous_const hc),
      isOpen_lt hc continuous_const⟩
  apply Continuous.if _ continuous_const continuous_const
  intro t ht
  rw [hcl.frontier_eq] at ht
  exact False.elim ht
noncomputable def dfY (s : unitInterval) (t : dXr) : unitInterval :=
  ⟨(1 - (s : ℝ)) * t.val + (s : ℝ) * ds4 t, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) t.val.property.1)
        (mul_nonneg s.property.1 (ds4 t).property.1)
    · have h0 := t.val.property.2
      have h1 := (ds4 t).property.2
      nlinarith [s.property.1, s.property.2]⟩
theorem aalK :
    Qk (fun z : unitInterval × dXr => dfY z.1 z.2) := by
  apply Continuous.subtype_mk
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (aalJ.comp continuous_snd)))
theorem aalL (s : unitInterval) (t : dXr) :
    (dfY s t : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < dfY s t := by
  rcases t.property with ht | ht
  · left
    have he : ds4 t = 0 := if_pos (by linarith)
    change (1 - (s : ℝ)) * t.val + (s : ℝ) * ds4 t < 1 / 4
    rw [he]
    change (1 - (s : ℝ)) * t.val + (s : ℝ) * 0 < 1 / 4
    nlinarith [s.property.1, t.val.property.1]
  · right
    have he : ds4 t = 1 := if_neg (by linarith)
    change (3 / 4 : ℝ) < (1 - (s : ℝ)) * t.val + (s : ℝ) * ds4 t
    rw [he]
    change (3 / 4 : ℝ) < (1 - (s : ℝ)) * t.val + (s : ℝ) * 1
    nlinarith [s.property.1, t.val.property.2]
@[simp] theorem aalM (t : dXr) : dfY 0 t = t.val := by
  apply Subtype.ext
  simp [dfY]
@[simp] theorem aalN (t : dXr) : dfY 1 t = ds4 t := by
  apply Subtype.ext
  simp [dfY]
theorem aalO (s : unitInterval) (t : dXr)
    (ht : t.val = 0 ∨ t.val = 1) : dfY s t = t.val := by
  rcases ht with ht | ht
  · have he : ds4 t = 0 := by simp [ds4, ht]
    apply Subtype.ext
    simp [dfY, ht, he]
  · have he : ds4 t = 1 := by norm_num [ds4, ht]
    apply Subtype.ext
    simp [dfY, ht, he]
end PoincareMT.aY
end
section
noncomputable section
open Set Topology
namespace PoincareMT.aY.gQE
def c4p (b : Bool) : Set ℝ :=
  Ioo (if b then 3 / 4 else 0) (if b then 1 else 1 / 4)
def ds1 (b : Bool) (t : c4p b) : unitInterval :=
  ⟨t, by
    have ht := t.property
    cases b <;> dsimp [c4p] at ht
    all_goals constructor <;> linarith [ht.1, ht.2]⟩
theorem aalq (b : Bool) : IsEmbedding (ds1 b) :=
  (IsEmbedding.subtypeVal.of_comp_iff).mp IsEmbedding.subtypeVal
theorem mCX (b : Bool) (t : c4p b) :
    (0 : ℝ) < ds1 b t ∧ (ds1 b t : ℝ) < 1 ∧
      ((ds1 b t : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < ds1 b t) := by
  have ht := t.property
  cases b <;> dsimp [ds1, c4p] at ht ⊢
  · exact ⟨ht.1, by linarith [ht.2], Or.inl ht.2⟩
  · exact ⟨by linarith [ht.1], ht.2, Or.inr ht.1⟩
variable {X κ : Type*} [Qd X] [T2Space X] [Finite κ]
  {A : κ → Type*} [∀ i, Qd (A i)] [∀ i, CompactSpace (A i)]
  {C : κ → Set X}
def kbM (W : ∀ i, (A i × unitInterval) ≃ₜ C i) (k : κ × Bool) : Set X :=
  (fun z => (W k.1 z : X)) ''
    {z | if k.2 then (1 / 2 : ℝ) ≤ z.2 else (z.2 : ℝ) ≤ 1 / 2}
omit [Finite κ] in
theorem aalr (W : ∀ i, (A i × unitInterval) ≃ₜ C i) (k : κ × Bool) :
    IsClosed (kbM W k) := by
  have hc : IsClosed {z : A k.1 × unitInterval |
      if k.2 then (1 / 2 : ℝ) ≤ z.2 else (z.2 : ℝ) ≤ 1 / 2} := by
    cases k.2
    · exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  exact (hc.isCompact.image (continuous_subtype_val.comp (W k.1).continuous)).isClosed
omit [Finite κ] [T2Space X] [∀ i, CompactSpace (A i)] in
theorem mCY
    (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (i : κ) (b : Bool) (a : A i) (t : c4p b) (k : κ × Bool) :
    (W i (a, ds1 b t) : X) ∈ kbM W k ↔ (i, b) = k := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hik : i = k.1 := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) (W i (a, ds1 b t)).property
        (he ▸ (W k.1 z).property)
    rcases k with ⟨j, c⟩
    dsimp at hik
    subst j
    have hez := (W i).injective (Subtype.ext he)
    subst z
    have hbc : b = c := by
      have ht := t.property
      cases b <;> cases c <;> try rfl
      all_goals dsimp [ds1, c4p] at ht hz
      all_goals exfalso; linarith [ht.1, ht.2]
    exact Prod.ext rfl hbc
  · rintro rfl
    refine ⟨(a, ds1 b t), ?_, rfl⟩
    have ht := t.property
    cases b <;> dsimp [ds1, c4p] at ht ⊢ <;>
      linarith [ht.1, ht.2]
theorem aals
    (R : Set X) (O : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ C i)
    (hCR : ∀ i, C i ⊆ R) (hOC : ∀ i, O i ⊆ C i)
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    ∃ H : (Σ k : κ × Bool, A k.1 × c4p k.2) ≃ₜ
        ↥(b21 R W ∩ dfW R O),
      ∀ k z, ((H ⟨k, z⟩).val : X) = W k.1 (z.1, ds1 k.2 z.2) := by
  let T := b21 R W ∩ dfW R O
  let f : (Σ k : κ × Bool, A k.1 × c4p k.2) → T := fun z =>
    ⟨⟨W z.1.1 (z.2.1, ds1 z.1.2 z.2.2), hCR _ (W _ _).property⟩,
      (kbN R W hCR hdis _ _).mpr
        (mCX _ _).2.2,
      mem_iUnion.mpr ⟨z.1.1, (hO _ _).mpr
        ⟨(mCX _ _).1, (mCX _ _).2.1⟩⟩⟩
  have aeh (z) : ((f z).val : X) = W z.1.1 (z.2.1, ds1 z.1.2 z.2.2) := rfl
  have hfemb (k : κ × Bool) : IsEmbedding (f ∘ Sigma.mk k) := by
    have he := IsEmbedding.subtypeVal.comp ((W k.1).isEmbedding.comp
      (IsEmbedding.id.prodMap (aalq k.2)))
    exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff.mp he
  have hfind : IsInducing f := by
    apply inducing_sigma.mpr
    refine ⟨fun k => (hfemb k).isInducing, ?_⟩
    intro k
    let U : Set T := (fun x : T => (x.val : X)) ⁻¹'
      (⋃ j : {j : κ × Bool // j ≠ k}, kbM W j.val)ᶜ
    refine ⟨U, ?_, ?_⟩
    · exact (isClosed_iUnion_of_finite
        (fun j : {j : κ × Bool // j ≠ k} => aalr W j.val)).isOpen_compl.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    · intro z
      change (¬ ((f z).val : X) ∈ ⋃ j : {j : κ × Bool // j ≠ k}, kbM W j.val) ↔ _
      rw [aeh]
      simp only [mem_iUnion, mCY W hdis]
      constructor
      · intro hz
        by_contra hn
        exact hz ⟨⟨z.1, hn⟩, rfl⟩
      · intro hz ⟨j, hj⟩
        exact j.property (hj.symm.trans hz)
  have hfinj : Function.Injective f := by
    intro z w he
    have hval := congrArg (fun x : T => (x.val : X)) he
    have hk : z.1 = w.1 := by
      apply (mCY W hdis z.1.1 z.1.2 z.2.1 z.2.2 w.1).mp
      rw [← aeh, hval, aeh]
      exact (mCY W hdis w.1.1 w.1.2 w.2.1 w.2.2 w.1).mpr rfl
    cases z with | mk k z =>
      cases w with | mk l w =>
        dsimp at hk
        subst l
        exact congrArg (Sigma.mk k) ((hfemb k).injective he)
  have hfsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2
    let z := (W i).symm ⟨x, hOC i hi⟩
    have hz : (W i z : X) = x := congrArg Subtype.val ((W i).apply_symm_apply _)
    have hoz := (hO i z).mp (hz ▸ hi)
    have hou : (z.2 : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < z.2 := by
      apply (kbN R W hCR hdis i z).mp
      have he : (⟨W i z, hCR i (W i z).property⟩ : R) = x := Subtype.ext hz
      rw [he]
      exact hx.1
    rcases hou with hlo | hhi
    · let t : c4p false := ⟨z.2, hoz.1, hlo⟩
      refine ⟨⟨(i, false), z.1, t⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hz
    · let t : c4p true := ⟨z.2, hhi, hoz.2⟩
      refine ⟨⟨(i, true), z.1, t⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hz
  exact ⟨({ toIsInducing := hfind, injective := hfinj } : IsEmbedding f).toHomeomorphOfSurjective
    hfsurj, fun _ _ => rfl⟩
end PoincareMT.aY.gQE
end
end
section
open Set
namespace PoincareMT.aY
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem qMw
    {C V : Set E} (hV : IsOpen V) (ell : E →ᴬ[ℝ] ℝ)
    (v : E) (hv : ell.contLinear v = 1)
    (amm : V ∩ {z | 0 ≤ ell z} ⊆ C) {x : E}
    (hxV : x ∈ V) (e0g : 0 ≤ ell x) : x ∈ closure (interior C) := by
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    exact zero_ne_one hval
  have hopen : IsOpenMap (ell : E → ℝ) :=
    ell.toAffineMap.isOpenMap ell.continuous
      (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hlin))
  have hclosure : closure {z : E | 0 < ell z} = {z : E | 0 ≤ ell z} := by
    change closure ((ell : E → ℝ) ⁻¹' Ioi 0) = (ell : E → ℝ) ⁻¹' Ici 0
    rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have hstrict : V ∩ {z : E | 0 < ell z} ⊆ interior C :=
    interior_maximal (fun z hz => amm ⟨hz.1, (show 0 < ell z from hz.2).le⟩)
      (hV.inter (isOpen_lt continuous_const ell.continuous))
  exact closure_mono hstrict (hV.inter_closure ⟨hxV, hclosure.symm ▸ e0g⟩)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem aaH1
    (A : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hA : A ≠ 0) :
    ∃ (a : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) (r : (Fin 3 → ℝ) →L[ℝ] (ℝ × ℝ)),
      Function.LeftInverse r a ∧ LeftInvOn a r {x | A x = 0} ∧ ∀ z,A (a z) = 0 := by
  classical
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ A.ker := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hA
    norm_num at h ⊢
    omega
  let p : (ℝ × ℝ) ≃ₗ[ℝ] A.ker := LinearEquiv.ofFinrankEq _ _ hdim
  let a : (ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := A.ker.subtype.comp p.toLinearMap
  have hai : Function.Injective a := Subtype.val_injective.comp p.injective
  obtain ⟨r,hr⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hai)
  have hra : Function.LeftInverse r a := fun z => LinearMap.congr_fun hr z
  refine ⟨a.toContinuousLinearMap,r.toContinuousLinearMap,hra,?_,?_⟩
  · intro x hx
    let z : A.ker := ⟨x,hx⟩
    have hz : a (p.symm z) = x := by change (p (p.symm z) : Fin 3 → ℝ) = x; simp [z]
    change a (r x) = x
    rw [←hz,hra]
  · intro z
    exact (p z).property
theorem qTF
    {X : Type*} [Qd X] {F L : Set X}
    (H : Qc X (Fin 3 → ℝ))
    (ell psi : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ) (u v : Fin 3 → ℝ)
    (dtG : ell.contLinear u = 0) (aaH2 : psi.contLinear u = 1)
    (b5D : ell.contLinear v = 1)
    (hF : ∀ y ∈ H.source,y ∈ F ↔ ell (H y) = 0)
    (hL : ∀ y ∈ H.source,y ∈ L ↔ ell (H y) = 0 ∧ psi (H y) = 0)
    (x : F) (hx : (x : X) ∈ H.source) (hHx : H x = 0) (hxL : (x : X) ∈ L) :
    ∃ (q : Qc F (ℝ × ℝ))
      (a : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ)) (r : (Fin 3 → ℝ) →L[ℝ] (ℝ × ℝ))
      (m : (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ) (ε : ℝ),
      0 < ε ∧ x ∈ q.source ∧ q.source ⊆ Subtype.val ⁻¹' H.source ∧
      q x = 0 ∧ q.target = ball 0 ε ∧ Convex ℝ q.target ∧
      Function.LeftInverse r a ∧ m w = 1 ∧
      (∀ y : F,q y = r (H y)) ∧
      (∀ z ∈ q.target,(q.symm z : X) = H.symm (a z)) ∧
      (∀ y ∈ q.source,(y : X) ∈ L ↔ m (q y) = 0) ∧
      ∀ y ∈ q.source,m (q y) = psi (H y) := by
  have ceA : ell 0 = 0 := by simpa only [hHx] using (hF x hx).mp x.property
  have cG5 : psi 0 = 0 := by simpa only [hHx] using ((hL x hx).mp hxL).2
  have hell (z : Fin 3 → ℝ) : ell z = ell.contLinear z := by
    have h := ell.toAffineMap.linearMap_vsub z 0
    change ell.contLinear (z-0) = ell z - ell 0 at h
    simpa only [vsub_eq_sub,sub_zero,ceA] using h.symm
  have aad (z : Fin 3 → ℝ) : psi z = psi.contLinear z := by
    have h := psi.toAffineMap.linearMap_vsub z 0
    change psi.contLinear (z-0) = psi z - psi 0 at h
    simpa only [vsub_eq_sub,sub_zero,cG5] using h.symm
  have hA : ell.contLinear.toLinearMap ≠ 0 := by
    intro h
    have hv := congrArg (fun k : (Fin 3 → ℝ) →ₗ[ℝ] ℝ => k v) h
    exact one_ne_zero (b5D.symm.trans hv)
  obtain ⟨a,r,hra,har,ha0⟩ := aaH1 ell.contLinear.toLinearMap hA
  have himage : H.IsImage F {z | ell z = 0} := fun {y} hy => (hF y hy).symm
  obtain ⟨q,hqs,hqt,hqf,hqi⟩ := H.ftk ell himage
    a.toContinuousAffineMap r.toContinuousAffineMap hra
    (fun z hz => har (by change ell z = 0 at hz; change ell.contLinear z = 0; rwa [hell] at hz))
    (fun z => by rw [hell]; exact ha0 z) x
  have hxq : x ∈ q.source := hqs.symm.subset hx
  have hqx : q x = 0 := by rw [hqf,hHx]; exact map_zero r
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp q.open_target 0 (hqx ▸ q.map_source hxq)
  let Q := (q.symm.restrOpen (ball 0 ε) isOpen_ball).symm
  have hQt : Q.target = ball 0 ε := by
    change q.target ∩ ball 0 ε = ball 0 ε
    exact inter_eq_right.mpr hball
  have hQs : Q.source = q.source ∩ q ⁻¹' ball 0 ε := by rfl
  let m := psi.contLinear.comp a
  have hvalue : ∀ y ∈ Q.source,m (Q y) = psi (H y) := by
    intro y hy
    have hyH := hqs.subset (hQs.subset hy).1
    have hy0 : ell.contLinear (H y) = 0 := by rw [←hell]; exact (hF y hyH).mp y.property
    change psi.contLinear (a (q y)) = psi (H y)
    rw [hqf]
    change psi.contLinear (a (r (H y))) = psi (H y)
    rw [har hy0,aad]
  refine ⟨Q,a,r,m,r u,ε,hε,?_,?_,?_,hQt,?_,hra,?_,?_,?_,?_,hvalue⟩
  · rw [hQs]
    exact ⟨hxq,by change q x ∈ ball 0 ε; rw [hqx]; exact mem_ball_self hε⟩
  · intro y hy
    exact hqs.subset (hQs.subset hy).1
  · exact hqx
  · rw [hQt]
    exact convex_ball 0 ε
  · change psi.contLinear (a (r u)) = 1
    rw [har dtG]
    exact aaH2
  · exact hqf
  · intro z hz
    exact hqi z (hball (hQt.subset hz))
  · intro y hy
    have hyq := (hQs.subset hy).1
    have hyH := hqs.subset hyq
    have hy0 : ell.contLinear (H y) = 0 := by rw [←hell]; exact (hF y hyH).mp y.property
    change (y : X) ∈ L ↔ psi.contLinear (a (q y)) = 0
    rw [hqf]
    change (y : X) ∈ L ↔ psi.contLinear (a (r (H y))) = 0
    rw [har hy0,←aad,hL y hyH,and_iff_right ((hF y hyH).mp y.property)]
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aes.aaH6
    {X ι : Type*} [Qd X]
    {e : ι → Qc X (Fin 3 → ℝ)} {S T T' R W : Set X} {y : X}
    (C : aes e S T y true)
    (hW : IsOpen W) (hyW : y ∈ W)
    (hagree : ∀ z ∈ W,z ∈ T' ↔ z ∈ T)
    (hR : ∀ z ∈ C.coordinates.source,C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (cW : ∀ z ∈ C.coordinates.source,
      C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0) :
    ∃ C' : aes e S T' y true,
      (∀ z ∈ C'.coordinates.source,C'.chart.symm z ∈ R ↔ 0 ≤ (C'.coordinates z).1.2) ∧
      ∀ z ∈ C'.coordinates.source,
        C'.chart.symm z ∈ frontier R ↔ (C'.coordinates z).1.2 = 0 := by
  let A := C.kfb hW hyW
  have hsub : A.coordinates.source ⊆ C.coordinates.source := by
    intro z hz
    exact hz.1
  let C' : aes e S T' y true := {
    chart := A.chart
    coordinates := A.coordinates
    compatible := A.compatible
    a3y := A.a3y
    bnt := A.bnt
    center_zero := A.center_zero
    ayI := A.ayI
    bwO := A.bwO
    bQR := A.bQR
    bnu := A.bnu
    bpz := fun z hz =>
      (hagree _ (C.qUk hW hyW z hz)).trans (A.bpz z hz) }
  exact ⟨C',fun z hz => hR z (hsub hz),fun z hz => cW z (hsub hz)⟩
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace Geometry.SimplicialComplex
theorem aaGC
    {E F : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.n9 f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x)
    (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (psi : E →ᴬ[ℝ] F) (aad : ∀ y ∈ B.space, psi y = psi x) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (w : E) (H : Qc E E),
      ell.contLinear w = 1 ∧ psi.contLinear w = 0 ∧ x ∈ H.source ∧ H x = x ∧
      H.source ⊆ interior K.space ∧ H.target ⊆ interior K.space ∧
      H ∈ jz E ∧
      (∀ y ∈ H.source, ell (H y) = f y) ∧
      (∀ y, psi (H y) = psi y) ∧ ∀ y, psi (H.symm y) = psi y := by
  classical
  obtain ⟨s, hsK, hxs, dax, V, hV, hxV, e1o⟩ :=
    K.gSk hK ⟨x, interior_subset hx⟩
  obtain ⟨sB, hsB, mJy⟩ := mem_space_iff.mp hxB
  have mJz : s ⊆ sB := dax sB (hBK hsB) mJy
  have eM9 (y : E) (hy : y ∈ s) : psi y = psi x :=
    aad y (B.convexHull_subset_space hsB (subset_convexHull ℝ _ (mJz hy)))
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have xQ : x ∈ O := by
    have hx' := hxV
    rw [← hOV] at hx'
    exact hx'
  have mJA : interior K.space ∩ O ⊆ (K.ags s).space := by
    intro y hy
    apply e1o
    refine ⟨⟨y, interior_subset hy.1⟩, ?_, rfl⟩
    rw [← hOV]
    exact hy.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hO) x ⟨hx, xQ⟩
  obtain ⟨ell, hell⟩ := hf s hsK
  have bFv (v : E) (hv : v ∈ s) : f v ≠ f x :=
    hreg v (K.down_closed hsK (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  have nW : ∃ v ∈ s, f v < f x := by
    by_contra h
    push Not at h
    have hgen : (s : Set E) ⊆ ell ⁻¹' Ioi (f x) := by
      intro v hv
      change f x < ell v
      rw [← hell (subset_convexHull ℝ _ hv)]
      exact lt_of_le_of_ne (h v hv) (bFv v hv).symm
    have hbad : f x < ell x := convexHull_min hgen
      ((convex_Ioi (f x)).affine_preimage ell.toAffineMap) hxs
    rw [← hell hxs] at hbad
    exact (lt_irrefl (f x)) hbad
  have tW : ∃ u ∈ s, f x < f u := by
    by_contra h
    push Not at h
    have hgen : (s : Set E) ⊆ ell ⁻¹' Iio (f x) := by
      intro u hu
      change ell u < f x
      rw [← hell (subset_convexHull ℝ _ hu)]
      exact lt_of_le_of_ne (h u hu) (bFv u hu)
    have hbad : ell x < f x := convexHull_min hgen
      ((convex_Iio (f x)).affine_preimage ell.toAffineMap) hxs
    rw [← hell hxs] at hbad
    exact (lt_irrefl (f x)) hbad
  obtain ⟨v, hvs, hv⟩ := nW
  obtain ⟨u, hus, hu⟩ := tW
  have o8 : f u - f v ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hv.trans hu))
  let w : E := (f u - f v)⁻¹ • (u - v)
  have cpe : psi.contLinear w = 0 := by
    have hlin : psi.contLinear (u - v) = psi u - psi v := by
      simpa only [vsub_eq_sub] using psi.contLinear_map_vsub u v
    dsimp only [w]
    rw [map_smul, hlin, eM9 u hus, eM9 v hvs, sub_self, smul_zero]
  have hslope (a : E →ᴬ[ℝ] ℝ) (hau : a u = f u) (hav : a v = f v) :
      a.contLinear w = 1 := by
    have hlin : a.contLinear (u - v) = a u - a v := by
      simpa only [vsub_eq_sub] using a.contLinear_map_vsub u v
    dsimp only [w]
    rw [map_smul, hlin, hau, hav]
    change (f u - f v)⁻¹ * (f u - f v) = 1
    exact inv_mul_cancel₀ o8
  let I := {t : Finset E | t ∈ K.faces ∧ s ⊆ t}
  have hI : {t : Finset E | t ∈ K.faces ∧ s ⊆ t}.Finite := hK.subset fun _ ht => ht.1
  let : Fintype I := hI.fintype
  choose A hA using fun t : I => hf t.val t.property.1
  have agh (t : I) : (A t).contLinear w = 1 := hslope (A t)
    (hA t (subset_convexHull ℝ _ (t.property.2 hus))).symm
    (hA t (subset_convexHull ℝ _ (t.property.2 hvs))).symm
  have ao3 : ∀ y ∈ ball x r, ∃ t : I, f y = A t y := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp (mJA (hball hy))
    let T : I := ⟨s ∪ t, ht.2, Finset.subset_union_left⟩
    exact ⟨T, hA T (convexHull_mono
      (show (t : Set E) ⊆ (s ∪ t : Finset E) from Finset.subset_union_right) hyt)⟩
  have hPL : k7 f (ball x r) := by
    let : Fintype K.faces := hK.fintype
    have hlocal := hf.mJB
      (locallyFinite_of_finite (fun t : K.faces => convexHull ℝ (t.val : Set E)))
    exact hlocal.mono isOpen_ball (hball.trans inter_subset_left)
  have cVn : ell.contLinear w = 1 := hslope ell
    (hell (subset_convexHull ℝ _ hus)).symm
    (hell (subset_convexHull ℝ _ hvs)).symm
  obtain ⟨H, hxH, hHx, hHB, mJC, apQ, mJD, aNc, ju⟩ :=
    OpenPartialHomeomorph.mJE hPL (convex_ball x r)
      A w agh ao3 ell cVn (mem_ball_self hr) (hell hxs)
  refine ⟨ell, w, H, cVn, cpe, hxH, hHx,
    hHB.trans (hball.trans inter_subset_left), mJC.trans (hball.trans inter_subset_left),
    apQ, ju, ?_, ?_⟩
  · intro y
    rw [mJD]
    change psi ((f y - ell y) • w +ᵥ y) = psi y
    simp only [ContinuousAffineMap.map_vadd, map_smul, cpe, smul_zero, zero_vadd]
  · intro y
    rw [aNc]
    change psi (-(f y - ell y) • w +ᵥ y) = psi y
    simp only [ContinuousAffineMap.map_vadd, map_smul, cpe, smul_zero, zero_vadd]
private theorem aaGD
    (ell : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ℝ) (w : (ℝ × ℝ) × ℝ)
    (hw : ell.contLinear w = 1) (eUq : w.1 = 0) (t : ℝ) :
    ∃ F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] ((ℝ × ℝ) × ℝ),
      ∀ z,F z = (z.1,ell z-t) := by
  let L := (LinearMap.fst ℝ (ℝ × ℝ) ℝ).prod ell.toAffineMap.linear
  have hsurj : Function.Surjective L := by
    rintro ⟨q,r⟩
    refine ⟨(q,0) + (r-ell.contLinear (q,0)) • w,?_⟩
    apply Prod.ext
    · change q + (r-ell.contLinear (q,0)) • w.1 = q
      rw [eUq,smul_zero,add_zero]
    · change ell.contLinear ((q,0) + (r-ell.contLinear (q,0)) • w) = r
      rw [map_add,map_smul,hw]
      change ell.contLinear (q,0) + (r-ell.contLinear (q,0))*1 = r
      ring
  let B := (LinearEquiv.ofBijective L
    ⟨LinearMap.injective_iff_surjective.mpr hsurj,hsurj⟩).toContinuousLinearEquiv.toContinuousAffineEquiv
  let F := B.trans (ContinuousAffineEquiv.constVAdd ℝ ((ℝ × ℝ) × ℝ) ((0,0),ell 0-t))
  refine ⟨F,?_⟩
  intro z
  apply Prod.ext
  · change (0 : ℝ × ℝ) + z.1 = z.1
    exact zero_add _
  · change ell 0-t + ell.contLinear z = ell z-t
    have h := ell.contLinear_map_vsub z 0
    simp only [vsub_eq_sub,sub_zero] at h
    rw [h]
    ring
theorem aaGE
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {f : ((ℝ × ℝ) × ℝ) → ℝ} (hf : K.n9 f) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices,f v ≠ f x)
    (B : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (hzero : ∀ z ∈ B.space,z.1 = 0) :
    ∃ H : Qc ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ),
      x ∈ H.source ∧ H x = 0 ∧ H.source ⊆ interior K.space ∧
      H ∈ jz ((ℝ × ℝ) × ℝ) ∧
      (∀ z ∈ H.source,(H z).1 = z.1) ∧
      ∀ z ∈ H.source,(H z).2 = f z-f x := by
  let psi := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
  obtain ⟨ell,w,T,cVn,cpe,hxT,hTx,hTs,_,hT,ju,aad,_⟩ :=
    K.aaGC hK hf hx hreg B hBK hxB psi
      (fun z hz => (hzero z hz).trans (hzero x hxB).symm)
  obtain ⟨F,hF⟩ := aaGD ell w cVn cpe (f x)
  let H := T.trans F.toHomeomorph.toOpenPartialHomeomorph
  have hHs : H.source = T.source := by
    change T.source ∩ T ⁻¹' univ = T.source
    simp
  have hvalue (z) : H z = ((T z).1,ell (T z)-f x) := hF (T z)
  refine ⟨H,hHs.symm.subset hxT,?_,hHs.subset.trans hTs,?_,?_,?_⟩
  · rw [hvalue,hTx,hzero x hxB]
    have he := ju x hxT
    rw [hTx] at he
    simp [he]
  · exact (jz _).trans hT
      ⟨adV F.toContinuousAffineMap isOpen_univ,
        adV F.symm.toContinuousAffineMap isOpen_univ⟩
  · intro z _
    rw [hvalue]
    exact aad z
  · intro z hz
    rw [hvalue,ju z (hHs.subset hz)]
theorem aaD4
    {f : ((ℝ × ℝ) × ℝ) → ℝ} {U : Set ((ℝ × ℝ) × ℝ)}
    (hf : k7 f U) {x : (ℝ × ℝ) × ℝ} (hx : x ∈ U) :
    ∃ (V : Set ((ℝ × ℝ) × ℝ)) (W : Set ℝ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ W.Finite ∧
      ∀ y ∈ V, y.1 = 0 → f y ∉ W →
        ∃ H : Qc ((ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ),
          y ∈ H.source ∧ H y = 0 ∧ H.source ⊆ V ∧
          H ∈ jz ((ℝ × ℝ) × ℝ) ∧
          (∀ z ∈ H.source,(H z).1 = z.1) ∧
          ∀ z ∈ H.source,(H z).2 = f z-f y := by
  classical
  let a := ((LinearMap.fst ℝ ℝ ℝ).comp
    (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let b := ((LinearMap.snd ℝ ℝ ℝ).comp
    (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  obtain ⟨K,hK,hxK,hKU,hfK⟩ := hf x hx
  let N := hK.toFinset.sup Finset.card
  have hN (s) (hs : s ∈ K.faces) : s.card ≤ N+1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L,hL,hLK,_,aRQ⟩ :=
    K.bNi hK hN {a,b}
  have ha : L.aTV a := aRQ a (by simp)
  have hb : L.aTV b := aRQ b (by simp)
  let A := L.f7b a
  let B := A.f7b b
  have hAL : A ≤ L := fun _ hs => hs.1
  have hBA : B ≤ A := fun _ hs => hs.1
  have hAs : A.space = L.space ∩ {z | a z = 0} := L.gSh a ha
  have hBs : B.space = A.space ∩ {z | b z = 0} :=
    A.gSh b (fun s hs => hb s (hAL hs))
  refine ⟨interior L.space,f '' L.vertices,isOpen_interior,?_,?_,
    (L.asy hL).image f,?_⟩
  · rwa [hLK.aaN]
  · rw [hLK.aaN]
    exact interior_subset.trans hKU
  · intro y hy hyzero hyW
    have hyB : y ∈ B.space := by
      rw [hBs,hAs]
      exact ⟨⟨interior_subset hy,congrArg Prod.fst hyzero⟩,congrArg Prod.snd hyzero⟩
    have aQp (z) (hz : z ∈ B.space) : z.1 = 0 := by
      rw [hBs,hAs] at hz
      exact Prod.ext hz.1.2 hz.2
    exact L.aaGE hL
      (hLK.a50 hfK) hy (fun v hv h => hyW ⟨v,hv,h⟩)
      B (fun s hs => hAL (hBA hs)) hyB aQp
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem fF.mHd
    {f : E → ℝ} {S : Set E} (hf : fF f S) (c : ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = S ∩ {x | f x ≤ c} := by
  classical
  obtain ⟨K, hK, rfl, hf⟩ := hf
  let : Finite K.faces := hK.to_subtype
  choose A hA using fun s : K.faces => hf s.val s.property
  have ahw (s : K.faces) : ∃ J : SimplicialComplex ℝ E,
      J.faces.Finite ∧ J.space = convexHull ℝ (s.val : Set E) ∩ {x | f x ≤ c} := by
    obtain ⟨T, hT, hTs⟩ := K.mGE s.property
      (ContinuousAffineMap.id ℝ E)
    have czz : T.space = convexHull ℝ (s.val : Set E) := by simpa using hTs
    let B : E →ᵃ[ℝ] ℝ := (A s).toAffineMap - AffineMap.const ℝ E c
    obtain ⟨J, hJ, hJs⟩ := T.bKa hT {B}
    refine ⟨J, hJ, hJs.trans ?_⟩
    rw [czz]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (hA s hx) ▸ (sub_nonpos.mp hle)⟩
    · rintro ⟨hx, hle⟩
      change _ ∧ A s x - c ≤ 0
      exact ⟨hx, sub_nonpos.mpr ((hA s hx) ▸ hle)⟩
  choose J hJ hJs using ahw
  obtain ⟨L, hL, hLs, _⟩ := SimplicialComplex.bcW J hJ
  refine ⟨L, hL, hLs.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hxs⟩ := mem_iUnion.mp hx
    have hx' := (hJs s).subset hxs
    exact ⟨K.convexHull_subset_space s.property hx'.1, hx'.2⟩
  · rintro ⟨hx, hle⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, (hJs ⟨s, hs⟩).symm.subset ⟨hxs, hle⟩⟩
theorem fF.aax3
    {f : E → ℝ} {S : Set E} (hf : fF f S) (c : ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = S ∩ {x | c ≤ f x} := by
  have hn := hf.postcomp (-ContinuousAffineMap.id ℝ ℝ)
  obtain ⟨L, hL, hLs⟩ := hn.mHd (-c)
  exact ⟨L, hL, by simpa using hLs⟩
namespace SimplicialComplex
theorem aax4
    {ι : Type*} [Finite ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (U : ι → Set E) (f : ι → E → ℝ)
    (hf : ∀ i, fF (f i) (U i)) (hUK : ∀ i, U i ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (P N : ι → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧ R.space = K.space ∧
      ∀ i, P i ≤ R ∧ N i ≤ R ∧ (P i).faces.Finite ∧ (N i).faces.Finite ∧
        (P i).space = U i ∩ {x | 0 ≤ f i x} ∧
        (N i).space = U i ∩ {x | f i x ≤ 0} ∧
        (P i).space ∪ (N i).space = U i ∧
        (P i).space ∩ (N i).space = U i ∩ {x | f i x = 0} ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (P i).vertices) → s ∈ (P i).faces) ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (N i).vertices) → s ∈ (N i).faces) := by
  classical
  choose P₀ hP₀ cws using fun i => (hf i).aax3 0
  choose N₀ hN₀ e03 using fun i => (hf i).mHd 0
  let C : ι × Bool → SimplicialComplex ℝ E := fun j => if j.2 then P₀ j.1 else N₀ j.1
  have hC (j : ι × Bool) : (C j).faces.Finite := by
    rcases j with ⟨i, b⟩
    cases b
    · exact hN₀ i
    · exact hP₀ i
  have hCK (j : ι × Bool) : (C j).space ⊆ K.space := by
    rcases j with ⟨i, b⟩
    cases b
    · exact (e03 i).subset.trans (inter_subset_left.trans (hUK i))
    · exact (cws i).subset.trans (inter_subset_left.trans (hUK i))
  obtain ⟨R, L, hR, hRK, hL⟩ :=
    K.b27 hK C hC hCK
  refine ⟨R, (fun i => L (i, true)), (fun i => L (i, false)), hR, hRK,
    hRK.aaN, ?_⟩
  intro i
  have hP : (L (i, true)).space = U i ∩ {x | 0 ≤ f i x} :=
    (hL (i, true)).2.1.trans (cws i)
  have hN : (L (i, false)).space = U i ∩ {x | f i x ≤ 0} :=
    (hL (i, false)).2.1.trans (e03 i)
  refine ⟨(hL (i, true)).1, (hL (i, false)).1,
    hR.subset (hL (i, true)).1, hR.subset (hL (i, false)).1, hP, hN,
    ?_, ?_, (hL (i, true)).2.2, (hL (i, false)).2.2⟩
  · rw [hP, hN]
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      exact (le_total 0 (f i x)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  · rw [hP, hN]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hp⟩, _, hn⟩
      exact ⟨hx, le_antisymm hn hp⟩
    · rintro ⟨hx, heq⟩
      exact ⟨⟨hx, heq.ge⟩, hx, heq.le⟩
end SimplicialComplex
end Geometry
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aaxD
    (L D : SimplicialComplex ℝ E) (hDL : D.faces ⊆ L.faces)
    {r : Finset E} (hr : r ∈ L.faces) (x : L.space)
    (hx : (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (r : Set E)))
    (iJ : (Subtype.val ⁻¹' D.space : Set L.space) ∈ 𝓝 x)
    {t : Finset E} (ht : t ∈ L.faces) (hrt : r ⊆ t) : t ∈ D.faces := by
  obtain ⟨N, hND, hN, hxN⟩ := mem_nhds_iff.mp iJ
  obtain ⟨U, hU, hUN⟩ := isOpen_induced_iff.mp hN
  have hxU : (x : E) ∈ U := (Set.ext_iff.mp hUN x).mpr hxN
  have hxt : (x : E) ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hrt) (intrinsicInterior_subset hx)
  obtain ⟨y, hyt, hyU⟩ :=
    (convex_convexHull ℝ (t : Set E)).cwx hU ⟨x, hxt, hxU⟩
  have hyL : y ∈ L.space := L.convexHull_subset_space ht (intrinsicInterior_subset hyt)
  have hyD : y ∈ D.space := hND ((Set.ext_iff.mp hUN ⟨y, hyL⟩).mp hyU)
  obtain ⟨u, hu, hyu⟩ := mem_space_iff.mp hyD
  exact D.down_closed hu (L.aIr ht (hDL hu) hyt hyu)
    ((L.nonempty_of_mem_faces hr).mono hrt)
end Geometry.SimplicialComplex
end
section
open Set Geometry aDv
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem gRl
    {K : SimplicialComplex ℝ E} {v0 v1 v2 : E}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (hs : ({v0, v1, v2} : Finset E) ∈ K.faces) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ)),
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (affineSpan ℝ ({v0, v1, v2} : Set E)) ∧
      F (0, 0) = v0 ∧ F (1, 0) = v1 ∧ F (0, 1) = v2 ∧
      F '' convexHull ℝ (range atV) = convexHull ℝ ({v0, v1, v2} : Set E) ∧
      F '' segment ℝ (0, 0) (1, 0) = convexHull ℝ ({v0, v1} : Set E) ∧
      R '' convexHull ℝ ({v0, v1, v2} : Set E) = convexHull ℝ (range atV) ∧
      (∀ z, F z ∈ convexHull ℝ ({v0, v1} : Set E) → z.2 = 0) := by
  classical
  let f : E → ℝ × ℝ := fun v => if v = v1 then (1, 0) else if v = v2 then (0, 1) else (0, 0)
  obtain ⟨R, hR⟩ := (K.indep hs).eBT f
  have hR0 : R v0 = (0, 0) := by
    simpa [f, h01, h02] using hR (by simp : v0 ∈ ({v0, v1, v2} : Finset E))
  have hR1 : R v1 = (1, 0) := by
    simpa [f] using hR (by simp : v1 ∈ ({v0, v1, v2} : Finset E))
  have hR2 : R v2 = (0, 1) := by
    simpa [f, h12.symm] using hR (by simp : v2 ∈ ({v0, v1, v2} : Finset E))
  let F : (ℝ × ℝ) →ᴬ[ℝ] E :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (v1 - v0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v2 - v0)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (ℝ × ℝ) v0
  have hF0 : F (0, 0) = v0 := by simp [F]
  have hF1 : F (1, 0) = v1 := by simp [F]
  have hF2 : F (0, 1) = v2 := by simp [F]
  have hspan : affineSpan ℝ (range atV) = ⊤ :=
    ciL.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [Module.finrank_prod])
  have hRF : R.toAffineMap.comp F.toAffineMap = AffineMap.id ℝ (ℝ × ℝ) := by
    apply AffineMap.ext_on hspan
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change R (F (0, 0)) = (0, 0)
      rw [hF0, hR0]
    · change R (F (1, 0)) = (1, 0)
      rw [hF1, hR1]
    · change R (F (0, 1)) = (0, 1)
      rw [hF2, hR2]
  have hleft : Function.LeftInverse R F := fun z => congrArg (fun a => a z) hRF
  have hFR : EqOn (F ∘ R) id (affineSpan ℝ ({v0, v1, v2} : Set E)) := by
    apply AffineMap.eqOn_affineSpan (f := F.toAffineMap.comp R.toAffineMap)
      (g := AffineMap.id ℝ E)
    intro x hx
    change F (R x) = x
    rcases hx with h | h | h
    · rw [h, hR0, hF0]
    · rw [h, hR1, hF1]
    · rw [h, hR2, hF2]
  have am4 : F '' range atV = ({v0, v1, v2} : Set E) := by
    rw [← range_comp]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl hF0
      · exact Or.inr (Or.inl hF1)
      · exact Or.inr (Or.inr hF2)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hF0⟩
      · exact ⟨1, hF1⟩
      · exact ⟨2, hF2⟩
  have n8 : F '' convexHull ℝ (range atV) =
      convexHull ℝ ({v0, v1, v2} : Set E) := by
    exact (F.toAffineMap.image_convexHull _).trans (congrArg (convexHull ℝ) am4)
  have u6 : F '' segment ℝ (0, 0) (1, 0) =
      convexHull ℝ ({v0, v1} : Set E) := by
    have himage := F.toAffineMap.image_convexHull ({(0, 0), (1, 0)} : Set (ℝ × ℝ))
    rw [convexHull_pair] at himage
    refine himage.trans ?_
    change convexHull ℝ (F '' ({(0, 0), (1, 0)} : Set (ℝ × ℝ))) = _
    simp only [image_insert_eq, image_singleton, hF0, hF1]
  have kdv : R '' convexHull ℝ ({v0, v1, v2} : Set E) =
      convexHull ℝ (range atV) := by
    rw [← n8, ← image_comp]
    have hfun : R ∘ F = id := funext hleft
    rw [hfun, image_id]
  refine ⟨F, R, hleft, hFR, hF0, hF1, hF2, n8, u6, kdv, ?_⟩
  intro z hz
  obtain ⟨w, hw, hwz⟩ := u6.symm.subset hz
  have e0q : w = z := hleft.injective hwz
  subst w
  rcases hw with ⟨a, b, _, _, _, heq⟩
  have h := congrArg Prod.snd heq
  simpa using h.symm
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaSf
    {X ι κ : Type*} [Qd X]
    (e : ι → Qc X V3)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    {R r O : Set X} (hr : Qf r) (hrR : r ⊆ R) (S : κ → Set X)
    (hlocal : ∀ y ∈ r, ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ j x, H x ∈ S j ↔ x ∈ S j) ∧
      (∀ x ∈ R, H x ∈ interior R ∨ H x = x) ∧ H y ∈ interior R) :
    ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (H.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ j x, H x ∈ S j ↔ x ∈ S j) ∧
      (∀ x ∈ R, H x ∈ interior R ∨ H x = x) ∧ H '' r ⊆ interior R := by
  classical
  choose F akw arE hFS aL7 hFy using fun y : r => hlocal y y.property
  have hpres (y : r) {x : X} (hx : x ∈ interior R) : F y x ∈ interior R := by
    rcases aL7 y x (interior_subset hx) with hi | heq
    · exact hi
    · exact heq.symm ▸ hx
  obtain ⟨T,hT⟩ := hr.elim_finite_subcover (fun y : r => F y ⁻¹' interior R)
    (fun y => isOpen_interior.preimage (F y).continuous)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hFy ⟨y,hy⟩⟩)
  have hfinite (T : Finset r) : ∃ H : X ≃ₜ X,
      (∀ i j, (e i).symm.trans (H.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      EqOn H id Oᶜ ∧ (∀ j x, H x ∈ S j ↔ x ∈ S j) ∧
      (∀ x ∈ R, H x ∈ interior R ∨ H x = x) ∧
      ∀ y ∈ T, ∀ x ∈ R, F y x ∈ interior R → H x ∈ interior R := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl X,?_,fun _ _ => rfl,fun _ _ => Iff.rfl,
        fun _ _ => Or.inr rfl,?_⟩
      · intro i j
        simpa using he i j
      · simp
    | @insert y T hy ih =>
      obtain ⟨H,apQ,auH,hHS,dIs,hHT⟩ := ih
      refine ⟨H.trans (F y),b3b e hcover H (F y) apQ (akw y),
        ?_,?_,?_,?_⟩
      · intro x hx
        change F y (H x) = x
        rw [auH hx,id_eq]
        exact arE y hx
      · intro j x
        exact (hFS y j (H x)).trans (hHS j x)
      · intro x hx
        change F y (H x) ∈ interior R ∨ F y (H x) = x
        rcases dIs x hx with hi | hf
        · exact Or.inl (hpres y hi)
        · rw [hf]
          exact aL7 y x hx
      · intro z hz x hx hzF
        change F y (H x) ∈ interior R
        rcases Finset.mem_insert.mp hz with rfl | hz
        · rcases dIs x hx with hi | hf
          · exact hpres z hi
          · rwa [hf]
        · exact hpres y (hHT z hz x hx hzF)
  obtain ⟨H,apQ,auH,hHS,dIs,hHT⟩ := hfinite T
  refine ⟨H,apQ,?_,auH,hHS,dIs,?_⟩
  · intro i j
    have hinv := (jz V3).symm (apQ j i)
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm,OpenPartialHomeomorph.trans_assoc,
      Homeomorph.symm_toOpenPartialHomeomorph] using hinv
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hyT,hyx⟩ := mem_iUnion₂.mp (hT hx)
    exact hHT y hyT x (hrR hx) hyx
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem q4u
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {A U : Set K.space} (hA : Qf A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ (L : SimplicialComplex ℝ E) (V : Set K.space),
      L.faces.Finite ∧ L.space ⊆ K.space ∧ IsOpen V ∧ A ⊆ V ∧
      Subtype.val '' V ⊆ L.space ∧
      (Subtype.val : K.space → E) ⁻¹' L.space ⊆ U := by
  classical
  choose J V hJ hJK hV hxV hVJ hJU using fun x : A =>
    K.a7f hK x.val hU (hAU x.property)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover V hV (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  obtain ⟨L, hL, hLs, _⟩ := bcW
    (fun i : t => J i.val) (fun i => hJ i.val)
  refine ⟨L, ⋃ i : t, V i.val, hL, ?_,
    isOpen_iUnion (fun i => hV i.val), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hLs.subset hy)
    exact hJK i.val hi
  · intro x hx
    obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hxi⟩
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact hLs.symm.subset (mem_iUnion.mpr
      ⟨i, hVJ i.val (mem_image_of_mem Subtype.val hxi)⟩)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hLs.subset hx)
    exact hJU i.val hi
end Geometry.SimplicialComplex
end
section
open Set
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem Convex.rwF
    {C : Set E} (hC : Convex ℝ C) (A : E →ᴬ[ℝ] ℝ)
    (hA : ∀ x ∈ C, A x ≤ 0) {g : E → ℝ} (hg : Qj g C)
    (ao3 : ∀ x ∈ C, g x = 0 ∨ g x = A x) :
    EqOn g (fun _ => 0) C ∨ EqOn g A C := by
  classical
  by_cases hne : ∃ x ∈ C, A x < 0
  · obtain ⟨x, hx, hxneg⟩ := hne
    let U := C ∩ {y | A y < 0}
    have hU : Convex ℝ U := hC.inter ((convex_Iio (0 : ℝ)).affine_preimage A.toAffineMap)
    have hratio : Qj (fun y => g y / A y) U :=
      (hg.mono inter_subset_left).div A.continuous.continuousOn
        (fun y hy => ne_of_lt hy.2)
    have ae5 : MapsTo (fun y => g y / A y) U ({0, 1} : Set ℝ) := by
      intro y hy
      rcases ao3 y hy.1 with h | h
      · simp [h]
      · simp [h, ne_of_lt (show A y < 0 from hy.2)]
    have hconstant (y : E) (hy : y ∈ U) : g y / A y = g x / A x :=
      hU.isPreconnected.constant_of_mapsTo
        (((finite_singleton (1 : ℝ)).insert 0).isDiscrete) hratio ae5 hy ⟨hx, hxneg⟩
    rcases ao3 x hx with amE | achV
    · left
      intro y hy
      by_cases hAy : A y = 0
      · exact (ao3 y hy).elim id (fun h => h.trans hAy)
      · have h := hconstant y ⟨hy, lt_of_le_of_ne (hA y hy) hAy⟩
        rw [amE, zero_div] at h
        exact (div_eq_zero_iff.mp h).resolve_right hAy
    · right
      intro y hy
      by_cases hAy : A y = 0
      · exact (ao3 y hy).elim (fun h => h.trans hAy.symm) id
      · have h := hconstant y ⟨hy, lt_of_le_of_ne (hA y hy) hAy⟩
        rw [achV, div_self (ne_of_lt hxneg)] at h
        exact (div_eq_one_iff_eq hAy).mp h
  · left
    intro x hx
    have hzero : A x = 0 := le_antisymm (hA x hx) (not_lt.mp (fun h => hne ⟨x, hx, h⟩))
    exact (ao3 x hx).elim id (fun h => h.trans hzero)
theorem Convex.achW
    {C : Set E} (hC : Convex ℝ C) (A : E →ᴬ[ℝ] ℝ)
    (hA : (∀ x ∈ C, A x ≤ 0) ∨ (∀ x ∈ C, 0 ≤ A x))
    {g : E → ℝ} (hg : Qj g C)
    (ao3 : ∀ x ∈ C, g x = 0 ∨ g x = A x) :
    EqOn g (fun _ => 0) C ∨ EqOn g A C := by
  rcases hA with hA | hA
  · exact Convex.rwF hC A hA hg ao3
  · have h := Convex.rwF hC (-A)
      (fun x hx => neg_nonpos.mpr (hA x hx)) hg.neg (by
        intro x hx
        exact (ao3 x hx).imp (fun h => by simp [h]) (fun h => by simp [h]))
    exact h.imp (fun h x hx => neg_eq_zero.mp (h hx))
      (fun h x hx => neg_injective (h hx))
namespace Geometry
theorem fF.nay
    {f g : E → ℝ} {C : Set E} (hf : fF f C)
    (hg : Qj g C) (ao3 : ∀ x ∈ C, g x = 0 ∨ g x = f x) :
    fF g C := by
  classical
  obtain ⟨K, hK, rfl, q7⟩ := hf
  choose A hA using fun t : K.faces => q7 t.val t.property
  let : Fintype K.faces := hK.fintype
  let cuts : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun t : K.faces => (A t).toAffineMap)
  let N := hK.toFinset.sup Finset.card
  have hN (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr ht)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, ahw⟩ := K.bNi hK hN cuts
  refine ⟨L, hL, hLK.aaN, ?_⟩
  intro s hs
  obtain ⟨t, ht, hst⟩ := hLK.bDU s hs
  let tK : K.faces := ⟨t, ht⟩
  have j8 : (A tK).toAffineMap ∈ cuts := Finset.mem_image.mpr ⟨tK, Finset.mem_univ _, rfl⟩
  have hsK := hst.trans (K.convexHull_subset_space ht)
  have bOz : ∀ x ∈ convexHull ℝ (s : Set E), g x = 0 ∨ g x = A tK x := by
    intro x hx
    exact (ao3 x (hsK hx)).imp id (fun h => h.trans (hA tK (hst hx)))
  rcases Convex.achW (convex_convexHull ℝ (s : Set E))
    (A tK) (ahw _ j8 s hs) (hg.mono hsK) bOz with hz | ha
  · exact ⟨ContinuousAffineMap.const ℝ E 0, hz⟩
  · exact ⟨A tK, ha⟩
theorem fF.ejv [FiniteDimensional ℝ E]
    {f₀ f₁ g : E → ℝ} {C : Set E} (h₀ : fF f₀ C)
    (h₁ : fF f₁ C) (hg : Qj g C)
    (ao3 : ∀ x ∈ C, g x = f₀ x ∨ g x = f₁ x) :
    fF g C := by
  have hd : fF (fun x => g x - f₀ x) C :=
    (h₁.sub h₀).nay (hg.sub h₀.continuousOn) (by
      intro x hx
      exact (ao3 x hx).imp (fun h => by simp [h]) (fun h => by rw [h]))
  exact (hd.add h₀).congr (fun x _ => sub_add_cancel (g x) (f₀ x))
theorem fF.kp8
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {f₀ f₁ g : E → (ι → ℝ)} {C : Set E} (h₀ : fF f₀ C)
    (h₁ : fF f₁ C) (hg : Qj g C)
    (ao3 : ∀ x ∈ C, g x = f₀ x ∨ g x = f₁ x) :
    fF g C := by
  obtain ⟨K, hK, hKC, hfK⟩ := h₀
  have h₀ : fF f₀ C := ⟨K, hK, hKC, hfK⟩
  have aae (i : ι) : fF (fun x => g x i) K.space := by
    rw [hKC]
    let p : (ι → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj i).toContinuousAffineMap
    exact (h₀.postcomp p).ejv (h₁.postcomp p)
      ((continuous_apply i).comp_continuousOn hg) (fun x hx =>
        (ao3 x hx).imp (congrFun · i) (congrFun · i))
  obtain ⟨L, hL, hLK, q7⟩ := fF.f6J K hK aae
  exact ⟨L, hL, hLK.trans hKC, q7⟩
end Geometry
end
section
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qn ι)
theorem abYh
    [Qs A.asf] (agu : ∀ i : ι, {i} ∈ A.faces)
    (x : A.asf) [IsCyclic (Qg A.asf x)] :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR A)) + 1 := by
  classical
  obtain ⟨g, hg⟩ := exists_zpow_surjective (Qg A.asf x)
  let E := m8Y A g
  have hker (z : LinearMap.ker (ak5 A)) (hz : E z = 0) :
      (z : Edge A → ZMod 2) ∈ LinearMap.range (apR A) := by
    apply f8z A z z.property
    let c := ci9 A z z.property
    apply c.roZ agu x
    intro q
    obtain ⟨n, rfl⟩ := hg q
    have hcg : c.kps x g = 1 :=
      congrArg Multiplicative.ofAdd hz
    rw [map_zpow, hcg, one_zpow]
  let T : LinearMap.ker E →ₗ[ZMod 2] LinearMap.range (apR A) :=
    { toFun := fun z => ⟨z.val.val, hker z.val z.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Injective T := by
    intro z w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : LinearMap.range (apR A) => t.val) h
  have hk := LinearMap.finrank_le_finrank_of_injective hT
  have hr : Module.finrank (ZMod 2) (LinearMap.range E) ≤ 1 := by
    simpa using (LinearMap.range E).finrank_le
  have heq := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) E
  omega
end PreAbstractSimplicialComplex.afK
end
section
open Set Geometry
namespace PoincareMT.aY
theorem mKD
    {X : Type*} [Qd X]
    {A T T' K D D' : Set X}
    (hD : IsClosed D) (hD' : IsClosed D')
    (hT : T = K ∪ D) (hT' : T' = K ∪ D')
    (ajN : K ∩ D ⊆ D') (kO : Disjoint D' A) :
    ∃ W : Set X, IsOpen W ∧ A ∩ T' ⊆ W ∧
      (∀ z ∈ W, z ∈ T' ↔ z ∈ T) := by
  refine ⟨(D ∪ D')ᶜ,(hD.union hD').isOpen_compl,?_,?_⟩
  · intro z hz hbad
    have hzK : z ∈ K := by
      rcases hT'.subset hz.2 with h | h
      · exact h
      · exact False.elim (disjoint_left.mp kO h hz.1)
    rcases hbad with h | h
    · exact disjoint_left.mp kO (ajN ⟨hzK,h⟩) hz.1
    · exact disjoint_left.mp kO h hz.1
  · intro z hz
    rw [hT',hT]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact False.elim (hz (Or.inr h))
    · rintro (h | h)
      · exact Or.inl h
      · exact False.elim (hz (Or.inl h))
theorem aes.acpI
    {X ι : Type*} [Qd X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    {A T T' K D D' : Set X} {y : X} {boundary : Bool}
    (C : aes e A T y boundary)
    (hD : IsClosed D) (hD' : IsClosed D')
    (hT : T = K ∪ D) (hT' : T' = K ∪ D')
    (ajN : K ∩ D ⊆ D') (kO : Disjoint D' A)
    (hy : y ∈ A ∩ T') :
    Nonempty (aes e A T' y boundary) := by
  obtain ⟨W,hW,lU,hagree⟩ :=
    mKD hD hD' hT hT' ajN kO
  obtain ⟨C',_⟩ := C.rzH hW (lU hy)
    (fun _ _ => Iff.rfl) hagree
  exact ⟨C'⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
theorem qTt
    {E X : Type*} [Qd E] [Qd X] [T2Space X]
    {S U D : Set E} {R : Set X} {f k : E → X}
    (hD : Qf D) (hDS : D ⊆ interior S) (hUD : U ⊆ D)
    (hf : Qj f S) (hk : Qj k S)
    (aBq : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (aRx : ∀ x ∈ S, k x ∈ frontier R ↔ x ∈ frontier S)
    (aas : EqOn k f (S \ U)) :
    ∃ W : Set X, IsOpen W ∧ frontier R ⊆ W ∧
      ∀ z ∈ W, z ∈ k '' S ↔ z ∈ f '' S := by
  have hsub := hDS.trans interior_subset
  refine ⟨(f '' D ∪ k '' D)ᶜ,
    ((hD.image_of_continuousOn (hf.mono hsub)).isClosed.union
      (hD.image_of_continuousOn (hk.mono hsub)).isClosed).isOpen_compl,?_,?_⟩
  · rintro z hz (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact ((aBq x (hsub hx)).mp hz).2 (hDS hx)
    · exact ((aRx x (hsub hx)).mp hz).2 (hDS hx)
  · intro z hz
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hxu : x ∉ U := fun hh => hz (Or.inr ⟨x,hUD hh,rfl⟩)
      exact ⟨x,hx,(aas ⟨hx,hxu⟩).symm⟩
    · rintro ⟨x,hx,rfl⟩
      have hxu : x ∉ U := fun hh => hz (Or.inl ⟨x,hUD hh,rfl⟩)
      exact ⟨x,hx,aas ⟨hx,hxu⟩⟩
theorem acqU
    {X ι : Type*} [Qd X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    {S T T' W R : Set X} {y : X}
    (C : aes e S T y true)
    (wD : ∀ z ∈ C.coordinates.source,
      C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (afW : ∀ z ∈ C.coordinates.source,
      C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0)
    (hW : IsOpen W) (hyW : y ∈ W)
    (hT : ∀ z ∈ W, z ∈ T' ↔ z ∈ T) :
    ∃ C' : aes e S T' y true,
      (∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ R ↔
        0 ≤ (C'.coordinates z).1.2) ∧
      ∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ frontier R ↔
        (C'.coordinates z).1.2 = 0 := by
  let V := C.chart '' (C.chart.source ∩ W)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source
    (C.chart.open_source.inter hW) inter_subset_left
  have hVW (z : Fin 3 → ℝ) (hz : z ∈ V) : C.chart.symm z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := hz
    rw [C.chart.left_inv hx.1]
    exact hx.2
  let C' : aes e S T' y true := {
    chart := C.chart
    coordinates := C.coordinates.restrOpen V hV
    compatible := C.compatible
    a3y := C.a3y
    bnt := ⟨C.bnt,⟨y,⟨C.a3y,hyW⟩,rfl⟩⟩
    center_zero := C.center_zero
    ayI := fun _ hz => C.ayI hz.1
    bwO := C.bwO.mono (C.coordinates.restrOpen V hV).open_source inter_subset_left
    bQR := C.bQR.mono (C.coordinates.restrOpen V hV).open_target inter_subset_left
    bnu := fun z hz => C.bnu z hz.1
    bpz := fun z hz => (hT _ (hVW z hz.2)).trans (C.bpz z hz.1) }
  exact ⟨C',fun z hz => wD z hz.1,fun z hz => afW z hz.1⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aes.f60
    {X ι : Type*} [Qd X]
    {e : ι → Qc X (Fin 3 → ℝ)} {S T R : Set X} {y : X}
    (C : aes e S T y true)
    (hR : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔
      0 ≤ (C.coordinates z).1.2) :
    ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔
      (C.coordinates z).1.2 = 0 := by
  let H := C.chart.trans C.coordinates
  let A : C3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have hA : A.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
    intro hh
    have hh' := congrArg (fun L : C3 →ₗ[ℝ] ℝ => L ((0, 1), 0)) hh
    change (1 : ℝ) = 0 at hh'
    exact one_ne_zero hh'
  have kF (x : X) (hx : x ∈ H.source) : x ∈ R ↔ 0 ≤ A (H x) := by
    have hh := hR (C.chart x) hx.2
    rwa [C.chart.left_inv hx.1] at hh
  have cW := H.aN7 A.toContinuousAffineMap hA kF
  intro z hz
  have hzC := C.ayI hz
  have hx : C.chart.symm z ∈ H.source := by
    refine ⟨C.chart.map_target hzC, ?_⟩
    change C.chart (C.chart.symm z) ∈ C.coordinates.source
    rwa [C.chart.right_inv hzC]
  have hh := (cW.apply_mem_iff hx).symm
  change C.chart.symm z ∈ frontier R ↔
    (C.coordinates (C.chart (C.chart.symm z))).1.2 = 0 at hh
  simpa only [C.chart.right_inv hzC] using hh
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {P : Type*} [Qa P] [Qb ℝ P]
noncomputable def cLU : (P × ℝ) ≃L[ℝ] (P × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ P).prodCongr (ContinuousLinearEquiv.neg ℝ)
theorem rAN (z : P × ℝ) :
    cLU z = (z.1, -z.2) := rfl
noncomputable def dIc (f : P × ℝ → P × ℝ) (z : P × ℝ) : P × ℝ :=
  if 0 ≤ z.2 then f z else cLU (f (cLU z))
theorem e1h (f : P × ℝ → P × ℝ) {z : P × ℝ} (hz : 0 ≤ z.2) :
    dIc f z = f z := if_pos hz
theorem mIZ {f : P × ℝ → P × ℝ} {A : Set P} {r : ℝ}
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, (f z).2 = 0 ↔ z.2 = 0)
    {z : P × ℝ} (hz : z ∈ A ×ˢ Icc (-r) 0) :
    dIc f z = cLU (f (cLU z)) := by
  by_cases hn : 0 ≤ z.2
  · have ht : z.2 = 0 := le_antisymm hz.2.2 hn
    have hzpos : z ∈ A ×ˢ Icc (0 : ℝ) r := ⟨hz.1, hn, by linarith [hz.2.1]⟩
    have hft := (hfzero z hzpos).mpr ht
    rw [e1h f hn]
    have hrefl : cLU z = z := by
      exact Prod.ext rfl (by change -z.2 = z.2; rw [ht]; simp)
    rw [hrefl, rAN]
    exact Prod.ext rfl (by simp only [hft, neg_zero])
  · exact if_neg hn
theorem nfC {f : P × ℝ → P × ℝ} {A : Set P} {r : ℝ}
    (hfpos : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, 0 ≤ (f z).2)
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, (f z).2 = 0 ↔ z.2 = 0)
    {z : P × ℝ} (hz : z ∈ A ×ˢ Icc (-r) r) :
    0 ≤ (dIc f z).2 ↔ 0 ≤ z.2 := by
  by_cases hn : 0 ≤ z.2
  · rw [e1h f hn]
    exact iff_of_true (hfpos z ⟨hz.1, hn, hz.2.2⟩) hn
  · have jQB : cLU z ∈ A ×ˢ Icc (0 : ℝ) r :=
      ⟨hz.1, by change 0 ≤ -z.2; linarith, by change -z.2 ≤ r; linarith [hz.2.1]⟩
    have hp := hfpos _ jQB
    have hne : (f (cLU z)).2 ≠ 0 := by
      intro h
      have ht := (hfzero _ jQB).mp h
      change -z.2 = 0 at ht
      exact hn (by linarith)
    simp only [dIc, if_neg hn, rAN]
    change 0 ≤ -(f (z.1, -z.2)).2 ↔ 0 ≤ z.2
    exact iff_of_false (by
      change ¬0 ≤ -(f (cLU z)).2
      intro h
      exact hne (le_antisymm (by linarith) hp)) hn
theorem acuV {f : P × ℝ → P × ℝ} {A : Set P} {r : ℝ}
    (hfi : InjOn f (A ×ˢ Icc (0 : ℝ) r))
    (hfpos : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, 0 ≤ (f z).2)
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, (f z).2 = 0 ↔ z.2 = 0) :
    InjOn (dIc f) (A ×ˢ Icc (-r) r) := by
  intro z hz w hw heq
  have hsign : 0 ≤ z.2 ↔ 0 ≤ w.2 := by
    rw [← nfC hfpos hfzero hz,
      ← nfC hfpos hfzero hw, heq]
  by_cases hn : 0 ≤ z.2
  · have hm := hsign.mp hn
    rw [e1h f hn, e1h f hm] at heq
    exact hfi ⟨hz.1, hn, hz.2.2⟩ ⟨hw.1, hm, hw.2.2⟩ heq
  · have hm : ¬0 ≤ w.2 := fun h => hn (hsign.mpr h)
    simp only [dIc, if_neg hn, if_neg hm] at heq
    apply cLU.injective
    apply hfi _ _ (cLU.injective heq)
    · exact ⟨hz.1, by change 0 ≤ -z.2; linarith, by change -z.2 ≤ r; linarith [hz.2.1]⟩
    · exact ⟨hw.1, by change 0 ≤ -w.2; linarith, by change -w.2 ≤ r; linarith [hw.2.1]⟩
variable [FiniteDimensional ℝ P]
theorem acuW {f : P × ℝ → P × ℝ}
    {A : Set P} {r : ℝ}
    (hf : fF f (A ×ˢ Icc (0 : ℝ) r))
    (hfzero : ∀ z ∈ A ×ˢ Icc (0 : ℝ) r, (f z).2 = 0 ↔ z.2 = 0) :
    fF (dIc f) (A ×ˢ Icc (-r) r) := by
  let J : (P × ℝ) ≃ᴬ[ℝ] (P × ℝ) := cLU.toContinuousAffineEquiv
  have bQh : J.symm '' (A ×ˢ Icc (0 : ℝ) r) = A ×ˢ Icc (-r) 0 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, by change -r ≤ -w.2; linarith [hw.2.2],
        by change -w.2 ≤ 0; linarith [hw.2.1]⟩
    · intro hz
      refine ⟨cLU z, ⟨hz.1, ?_, ?_⟩, ?_⟩
      · change 0 ≤ -z.2; linarith [hz.2.2]
      · change -z.2 ≤ r; linarith [hz.2.1]
      · exact J.symm_apply_apply z
  have hneg : fF
      (fun z => cLU (f (cLU z))) (A ×ˢ Icc (-r) 0) := by
    exact bQh ▸ (hf.b72 J).postcomp J.toContinuousAffineMap
  have hp : fF (dIc f) (A ×ˢ Icc (0 : ℝ) r) :=
    hf.congr (fun _ hz => (e1h f hz.2.1).symm)
  have hn : fF (dIc f) (A ×ˢ Icc (-r) 0) :=
    hneg.congr (fun _ hz => (mIZ hfzero hz).symm)
  have hcover : (A ×ˢ Icc (0 : ℝ) r) ∪ (A ×ˢ Icc (-r) 0) = A ×ˢ Icc (-r) r := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, by linarith [hz.2.1, hz.2.2], hz.2.2⟩
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.1, hz.2.2]⟩
    · intro hz
      by_cases hn : 0 ≤ z.2
      · exact Or.inl ⟨hz.1, hn, hz.2.2⟩
      · exact Or.inr ⟨hz.1, hz.2.1, (lt_of_not_ge hn).le⟩
  exact hcover ▸ bJZ hp hn
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aqa
theorem rzj
    {p : ℝ} (hp : 0 < p) {r : ℝ → ℝ × ℝ}
    (hr : fF r (Icc (0 : ℝ) 1))
    (abD : ∀ s t : unitInterval,
      (((r s).1 : Qh p), ((r s).2 : Qh p)) =
        (((r t).1 : Qh p), ((r t).2 : Qh p)) ↔
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {W : Set (ℝ × ℝ)} (hW : Qf W) :
    ∃ (I : Type) (_ : Finite I) (a b : I → ℝ × ℝ),
      (∀ i, a i ≠ b i) ∧
      (∀ i j, i ≠ j →
        segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆ {a i, b i}) ∧
      ∀ z ∈ W, ((z.1 : Qh p), (z.2 : Qh p)) ∈
        (fun t => (((r t).1 : Qh p), ((r t).2 : Qh p))) '' Icc (0 : ℝ) 1 ↔
        z ∈ ⋃ i, segment ℝ (a i) (b i) := by
  have hne : r 0 ≠ r (1 / 2) := by
    intro h
    have hh := (abD 0 ⟨1 / 2, by constructor <;> norm_num⟩).mp
      (congrArg (fun z : ℝ × ℝ => ((z.1 : Qh p), (z.2 : Qh p))) h)
    rcases hh with hh | ⟨_, hh⟩ | ⟨hh, _⟩ <;>
      have ht := congrArg Subtype.val hh <;> norm_num at ht
  have hnontriv : (r '' Icc (0 : ℝ) 1).Nontrivial :=
    ⟨r 0, mem_image_of_mem r (by constructor <;> norm_num),
      r (1 / 2), mem_image_of_mem r (by constructor <;> norm_num), hne⟩
  obtain ⟨L, hL, hdim, hacc, ko⟩ := acui hp hr hnontriv hW
  obtain ⟨I, hI, a, b, hab, oD, hself⟩ := acuj L hL hdim hacc
  exact ⟨I, hI, a, b, hab, hself, fun z hz => (ko z hz).trans (by rw [oD])⟩
end PoincareMT.aY.aqa
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acsQ
    {X ι κ : Type*} [Qd X] [T2Space X]
    {e : ι → Qc X V3}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (s : Finset κ) (U C : κ → Set X) (G : κ → X ≃ₜ X)
    (hdis : (s : Set κ).PairwiseDisjoint U)
    (hC : ∀ i ∈ s, Qf (C i)) (hCU : ∀ i ∈ s, C i ⊆ U i)
    (hfix : ∀ i ∈ s, EqOn (G i) id (C i)ᶜ)
    (hPL : ∀ k ∈ s, ∀ i j, (e i).symm.trans ((G k).toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3)
    (hInv : ∀ k ∈ s, ∀ i j, (e i).symm.trans ((G k).symm.toOpenPartialHomeomorph.trans (e j)) ∈
      jz V3) :
    ∃ (F : X ≃ₜ X) (K : Set X),
      Qf K ∧ K ⊆ ⋃ i ∈ s, C i ∧ EqOn F id Kᶜ ∧
      (∀ i ∈ s, EqOn F (G i) (U i)) ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      ∀ R : Set X, (∀ i ∈ s, (G i) ⁻¹' R = R) → F ⁻¹' R = R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hid : ∀ i j, (e i).symm.trans
        ((Homeomorph.refl X).toOpenPartialHomeomorph.trans (e j)) ∈
          jz V3 := by
      intro i j
      change (e i).symm.trans ((OpenPartialHomeomorph.refl X).trans (e j)) ∈ _
      simpa only [OpenPartialHomeomorph.refl_trans] using he i j
    exact ⟨Homeomorph.refl X, ∅, isCompact_empty, empty_subset _,
      fun _ _ => rfl, by simp, hid, hid, fun _ _ => rfl⟩
  | @insert k s hks ih =>
    have hs : (s : Set κ) ⊆ (↑(insert k s) : Set κ) := by simp
    obtain ⟨F, K, hK, hKC, arE, hFG, akw, auc, hmark⟩ :=
      ih (fun i hi j hj hij => hdis (hs hi) (hs hj) hij)
        (fun i hi => hC i (Finset.mem_insert_of_mem hi))
        (fun i hi => hCU i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfix i (Finset.mem_insert_of_mem hi))
        (fun i hi => hPL i (Finset.mem_insert_of_mem hi))
        (fun i hi => hInv i (Finset.mem_insert_of_mem hi))
    have hk : k ∈ insert k s := Finset.mem_insert_self _ _
    have hUk (x : X) (hx : x ∈ U k) : F x = x := by
      apply arE
      intro hxK
      obtain ⟨j, hj, hxC⟩ := mem_iUnion₂.mp (hKC hxK)
      exact disjoint_left.mp (hdis hk (Finset.mem_insert_of_mem hj)
        (fun h => hks (h ▸ hj))) hx (hCU j (Finset.mem_insert_of_mem hj) hxC)
    have hGU (i : κ) (hi : i ∈ insert k s) : MapsTo (G i) (U i) (U i) := by
      intro x hx
      by_contra hn
      have hnot : G i x ∉ C i := fun h => hn (hCU i hi h)
      have heq : G i x = x := (G i).injective (hfix i hi hnot)
      exact hn (heq.symm ▸ hx)
    refine ⟨F.trans (G k), K ∪ C k, hK.union (hC k hk), ?_, ?_, ?_,
      b3b e hcover F (G k) akw (hPL k hk),
      b3b e hcover (G k).symm F.symm (hInv k hk) auc, ?_⟩
    · intro x hx
      rcases hx with hx | hx
      · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hKC hx)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hx⟩
      · exact mem_iUnion₂.mpr ⟨k, hk, hx⟩
    · intro x hx
      change G k (F x) = x
      rw [arE (fun h => hx (Or.inl h))]
      exact hfix k hk (fun h => hx (Or.inr h))
    · intro i hi x hx
      change G k (F x) = G i x
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hUk x hx]
      · rw [hFG i hi hx]
        apply hfix k hk
        intro h
        exact disjoint_left.mp (hdis (Finset.mem_insert_of_mem hi) hk
          (fun h => hks (h ▸ hi))) (hGU i (Finset.mem_insert_of_mem hi) hx) (hCU k hk h)
    · intro R hR
      change F ⁻¹' ((G k) ⁻¹' R) = R
      rw [hR k hk]
      exact hmark R (fun i hi => hR i (Finset.mem_insert_of_mem hi))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acsh
    {E X ι : Type*} [Qd E] [T2Space E] [Qd X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    {K rim : Set E} (hK : Qf K)
    {S R : Set X} (hS : IsClosed S)
    {g : E → X} (hg : Qj g K)
    (kZ : ∀ x ∈ K, g x ∈ frontier R ↔ x ∈ rim)
    (fq : ∀ x ∈ K ∩ rim, g x ∈ S →
      ∃ C : aes e S (g '' K) (g x) true,
        ∀ z ∈ C.coordinates.source,
          C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0)
    {height : E → ℝ} (ju : Qj height K)
    (hnonneg : ∀ x ∈ K, 0 ≤ height x)
    (hzero : ∀ x ∈ K, height x = 0 ↔ x ∈ rim)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c < δ ∧
      ∀ x ∈ K, height x ≤ c → x ∉ rim → g x ∈ S →
        Nonempty (aes e S (g '' K) (g x) false) := by
  classical
  let Points := {x : E // x ∈ K ∩ rim ∧ g x ∈ S}
  choose C cW using fun x : Points => fq x x.property.1 x.property.2
  let U (x : Points) : Set X :=
    (C x).chart.source ∩ (C x).chart ⁻¹' (C x).coordinates.source
  have hU (x : Points) : IsOpen (U x) :=
    (C x).chart.isOpen_inter_preimage (C x).coordinates.open_source
  let W : Set X := (⋃ x : Points, U x) ∪ Sᶜ
  have hW : IsOpen W := (isOpen_iUnion hU).union hS.isOpen_compl
  have acsi (x : E) (hxK : x ∈ K) (aLw : x ∈ rim) : g x ∈ W := by
    by_cases hxS : g x ∈ S
    · let p : Points := ⟨x, ⟨hxK, aLw⟩, hxS⟩
      exact Or.inl (mem_iUnion.mpr ⟨p, (C p).a3y, (C p).bnt⟩)
    · exact Or.inr hxS
  have hbad : Qf (K ∩ g ⁻¹' Wᶜ) :=
    hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed hW.isClosed_compl)
      inter_subset_left
  obtain ⟨b, hb, hbound⟩ := hbad.exists_forall_le'
    (ju.mono inter_subset_left) (by
      intro x hx
      exact lt_of_le_of_ne (hnonneg x hx.1)
        (fun h => hx.2 (acsi x hx.1 ((hzero x hx.1).mp h.symm))))
  let c := min b δ / 2
  have hc : 0 < c := half_pos (lt_min hb hδ)
  have hcb : c < b := (half_lt_self (lt_min hb hδ)).trans_le (min_le_left b δ)
  have hcδ : c < δ := (half_lt_self (lt_min hb hδ)).trans_le (min_le_right b δ)
  refine ⟨c, hc, hcδ, ?_⟩
  intro x hxK hxc aLw hxS
  have hxW : g x ∈ W := by
    by_contra hn
    exact (hcb.trans_le (hbound x ⟨hxK, hn⟩)).not_ge hxc
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hxW.resolve_right (fun hn => hn hxS))
  have hxT : g x ∈ g '' K := mem_image_of_mem g hxK
  have aKe : 0 ≤ ((C p).coordinates ((C p).chart (g x))).1.2 := by
    have hh := ((C p).bnu _ hp.2).mp
      (by simpa only [(C p).chart.left_inv hp.1] using hxS)
    exact hh.2 rfl
  have mo : 0 < ((C p).coordinates ((C p).chart (g x))).1.2 := by
    apply lt_of_le_of_ne aKe
    intro h
    apply aLw ((kZ x hxK).mp ?_)
    have hh := (cW p _ hp.2).mpr h.symm
    simpa only [(C p).chart.left_inv hp.1] using hh
  exact ⟨(C p).acrp hp.1 hp.2 hxS hxT mo⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry
theorem fF.acnP
    {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, Qa (E i)] [∀ i, Qb ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {F G : Type*} [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qa G] [Qb ℝ G]
    (q : ∀ i, E i → F) (s : ∀ i, Set (E i)) (f : F → G)
    (hq : ∀ i, fF (q i) (s i))
    (hi : ∀ i, InjOn (q i) (s i))
    (hf : ∀ i, fF (f ∘ q i) (s i)) :
    fF f (⋃ i, q i '' s i) := by
  classical
  apply fF.iUnion
  intro i
  have hinv := (hq i).inverse (hi i).leftInvOn_invFunOn
  have hmap : MapsTo (Function.invFunOn (q i) (s i)) (q i '' s i) (s i) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(hi i).leftInvOn_invFunOn hx]
    exact hx
  apply ((hf i).comp hinv hmap).congr
  rintro _ ⟨x, hx, rfl⟩
  change f (q i (Function.invFunOn (q i) (s i) (q i x))) = f (q i x)
  rw [(hi i).leftInvOn_invFunOn hx]
end Geometry
namespace Homeomorph
theorem acnL
    {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, Qa (E i)] [∀ i, Qb ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    {F G : Type*} [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Qa G] [Qb ℝ G]
    {S : Set F} {T : Set G} (H : S ≃ₜ T)
    (q : ∀ i, E i → F) (s : ∀ i, Set (E i))
    (hq : ∀ i, fF (q i) (s i))
    (hi : ∀ i, InjOn (q i) (s i))
    (hcover : (⋃ i, q i '' s i) = S)
    (f : ∀ i, E i → G) (hf : ∀ i, fF (f i) (s i))
    (hvalue : ∀ i (x : s i),
      (H ⟨q i x, hcover ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem (q i) x.property⟩⟩ : G) =
        f i x) :
    H.f8 := by
  classical
  let g : F → G := fun x => if hx : x ∈ S then (H ⟨x, hx⟩ : G) else 0
  have clF (x : S) : g x = (H x : G) := by simp only [g, dif_pos x.property]
  have hcomp (i : ι) : fF (g ∘ q i) (s i) := by
    apply (hf i).congr
    intro x hx
    have hqx : q i x ∈ S := hcover ▸ mem_iUnion.mpr ⟨i, mem_image_of_mem (q i) hx⟩
    exact (hvalue i ⟨x, hx⟩).symm.trans (clF ⟨q i x, hqx⟩).symm
  refine ⟨g, ?_, fun x => (clF x).symm⟩
  rw [← hcover]
  exact fF.acnP q s g hq hi hcomp
end Homeomorph
end
section
universe u v
open Set Metric PoincareMT.aY.dO
namespace PreAbstractSimplicialComplex.afK
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
theorem rw3
    {X : Type u} [Qd X] [T2Space X] [Qm X]
    {ι : Type v} [Fintype ι] (A : Qn ι)
    (agu : ∀ i : ι, {i} ∈ A.faces)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D)
    (B : A.asf ≃ₜ N)
    (γ : C(Q2, X)) (hγ : ∀ z, γ z ∈ D)
    (yP : ∀ (Y : Type (max u v)) [Qd Y]
      [T2Space Y] [Qm Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ lift : C(Q2, Y), (∀ z, p (lift z) = γ z) → False) :
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 A)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR A)) + 1 := by
  classical
  let f : C(X, N) := ⟨fun x => ⟨r x, hDN (hr x)⟩, r.continuous.subtype_mk _⟩
  have hfix (x : X) (hx : x ∈ D) : r x = x := by
    rw [← H.toHomotopy.apply_one x]
    exact H.eq_fst 1 hx
  have bFy : range f = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hr x
    · intro hn
      exact ⟨n, Subtype.ext (hfix n hn)⟩
  have dfw : range s = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hs x
    · intro hn
      refine ⟨n, ?_⟩
      rw [← K.toHomotopy.apply_one n]
      exact K.eq_fst 1 hn
  let : Qm N := K.toHomotopy.iQ8
    ((dfw.trans bFy.symm).symm ▸ isConnected_range f.continuous)
  let : Qm A.asf := B.connectedSpace_iff.mpr inferInstance
  let δ : C(Q2, A.asf) :=
    ⟨fun z => B.symm ⟨γ z, hDN (hγ z)⟩,
      B.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
  let E := m8Y A
    (Path.Homotopic.Quotient.mk (acZ.map δ.continuous))
  have hker (z : LinearMap.ker (ak5 A)) (hz : E z = 0) :
      (z : Edge A → ZMod 2) ∈ LinearMap.range (apR A) := by
    apply f8z A z z.property
    let c := ci9 A z z.property
    by_contra hc
    let : Qm c.bundle.TotalSpace := c.iQ9 agu hc
    let p : c.bundle.TotalSpace → N := fun q => B (c.bundle.proj q)
    have hp : IsCoveringMap p := c.isCoveringMap.homeomorph_comp B
    have htwo (n : N) : (p ⁻¹' {n}).ncard = 2 := by
      have heq : p ⁻¹' {n} = c.bundle.proj ⁻¹' {B.symm n} := by
        ext q
        change B (c.bundle.proj q) = n ↔ c.bundle.proj q = B.symm n
        exact B.toEquiv.eq_symm_apply.symm
      rw [heq]
      exact c.iRa _
    obtain ⟨hq, hconn, gPb⟩ :=
      hp.mP5 hDN H hr K hs htwo
    let : Qm (cpC.Total p f) := hconn
    obtain ⟨q, hqγ⟩ := c.aciD δ hz
    have lV (z : Q2) : f (γ z) = p (q z) := by
      change f (γ z) = B (c.bundle.proj (q z))
      rw [hqγ]
      change f (γ z) = B (B.symm ⟨γ z, hDN (hγ z)⟩)
      rw [B.apply_symm_apply]
      exact Subtype.ext (hfix (γ z) (hγ z))
    let lift : C(Q2, cpC.Total p f) :=
      ⟨fun z => ⟨(γ z, q z), lV z⟩,
        (γ.continuous.prodMk q.continuous).subtype_mk _⟩
    exact yP (cpC.Total p f) (cpC.proj p f)
      hq gPb lift (fun _ => rfl)
  let T : LinearMap.ker E →ₗ[ZMod 2] LinearMap.range (apR A) :=
    { toFun := fun z => ⟨z.val.val, hker z.val z.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Injective T := by
    intro z w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : LinearMap.range (apR A) => t.val) h
  have hk := LinearMap.finrank_le_finrank_of_injective hT
  have hdim : Module.finrank (ZMod 2) (LinearMap.range E) ≤ 1 := by
    simpa using (LinearMap.range E).finrank_le
  have heq := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) E
  omega
end PreAbstractSimplicialComplex.afK
end
section
namespace PoincareMT.aY
open Module
theorem acF7
    {G : Type*} [Group G] (f : G →* Ql (Fin 3 → ℤ))
    (hf : Function.Injective f) :
    ∃ g : Fin 3 → G, ∀ c : G →* Ql (ZMod 2),
      (∀ i, c (g i) = 1) → ∀ q, c q = 1 := by
  classical
  let S : AddSubgroup (Fin 3 → ℤ) :=
    { carrier := {v | ∃ g, f g = Multiplicative.ofAdd v}
      zero_mem' := ⟨1, f.map_one⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x * y, by rw [map_mul, hx, hy]; rfl⟩
      neg_mem' := by
        rintro a ⟨x, hx⟩
        exact ⟨x⁻¹, by rw [map_inv, hx]; rfl⟩ }
  let F : G →* Ql S :=
    { toFun := fun g => Multiplicative.ofAdd ⟨Multiplicative.toAdd (f g), g, rfl⟩
      map_one' := Subtype.ext (congrArg Multiplicative.toAdd f.map_one)
      map_mul' := fun x y => Subtype.ext (congrArg Multiplicative.toAdd (f.map_mul x y)) }
  have hF : Function.Bijective F := by
    constructor
    · intro x y h
      apply hf
      exact congrArg (fun z : Ql S => Multiplicative.ofAdd
        (Multiplicative.toAdd z).val) h
    · intro z
      obtain ⟨g, hg⟩ := (Multiplicative.toAdd z).property
      exact ⟨g, Subtype.ext (congrArg Multiplicative.toAdd hg)⟩
  let e := MulEquiv.ofBijective F hF
  obtain ⟨r, b⟩ := S.toIntSubmodule.basisOfPid (Pi.basisFun ℤ (Fin 3))
  have hr : r ≤ 3 := by
    have h := S.toIntSubmodule.finrank_le
    rw [finrank_eq_card_basis b] at h
    simpa using h
  let g : Fin 3 → G := fun i =>
    if h : i.val < r then e.symm (Multiplicative.ofAdd (b ⟨i.val, h⟩)) else 1
  refine ⟨g, ?_⟩
  intro c hc q
  let a : S →+ ZMod 2 :=
    { toFun := fun z => Multiplicative.toAdd (c (e.symm (Multiplicative.ofAdd z)))
      map_zero' := by change c (e.symm 1) = 1; simp
      map_add' := by
        intro x y
        change c (e.symm (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) = _
        rw [map_mul, map_mul]
        rfl }
  have ha : a.toIntLinearMap = 0 := by
    apply b.ext
    intro i
    have hi : i.val < 3 := lt_of_lt_of_le i.isLt hr
    have h := hc ⟨i.val, hi⟩
    change Multiplicative.toAdd (c (e.symm (Multiplicative.ofAdd (b i)))) = 0
    have h' : c (e.symm (Multiplicative.ofAdd (b i))) = 1 := by
      simpa only [g, dif_pos i.isLt] using h
    exact congrArg Multiplicative.toAdd h'
  have hq := congrArg (fun l : S →ₗ[ℤ] ZMod 2 => l (Multiplicative.toAdd (e q))) ha
  change c (e.symm (e q)) = 1 at hq
  simpa using hq
end PoincareMT.aY
namespace PreAbstractSimplicialComplex.afK
theorem acF8
    {ι : Type*} [Fintype ι] (A : Qn ι)
    [Qs A.asf] (agu : ∀ i : ι, {i} ∈ A.faces)
    (x : A.asf)
    (f : Qg A.asf x →* Ql (Fin 3 → ℤ))
    (hf : Function.Injective f) :
    ∃ (eval : LinearMap.ker (ak5 A) →ₗ[ZMod 2] (Fin 3 → ZMod 2))
      (T : LinearMap.ker eval →ₗ[ZMod 2] LinearMap.range (apR A)),
      Function.Injective T := by
  classical
  obtain ⟨g, hg⟩ := PoincareMT.aY.acF7 f hf
  let eval := LinearMap.pi (fun i => m8Y A (g i))
  have hker (z : LinearMap.ker (ak5 A)) (hz : eval z = 0) :
      (z : Edge A → ZMod 2) ∈ LinearMap.range (apR A) := by
    apply f8z A z z.property
    let c := ci9 A z z.property
    apply c.roZ agu x
    apply hg (c.kps x)
    intro i
    exact congrArg Multiplicative.ofAdd (congrFun hz i)
  let T : LinearMap.ker eval →ₗ[ZMod 2] LinearMap.range (apR A) :=
    { toFun := fun z => ⟨z.val.val, hker z.val z.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨eval, T, ?_⟩
  intro z w h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun t : LinearMap.range (apR A) => t.val) h
end PreAbstractSimplicialComplex.afK
end
section
open Set PreAbstractSimplicialComplex.afK
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
theorem acbB (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2) (hK : K.faces.Finite)
    (B : Triangle K.lJ.toPreAbstractSimplicialComplex → Prop)
    (hne : ∃ t, B t) :
    ∃ e : Edge K.lJ.toPreAbstractSimplicialComplex,
      ∃ t, B t ∧ e.val ⊆ t.val ∧ ∀ u, B u → e.val ⊆ u.val → u = t := by
  classical
  let : Qi K.vertices := Classical.decEq _
  let A := K.lJ.toPreAbstractSimplicialComplex
  let F : Set (Finset E) := {s | ∃ t : Triangle A, B t ∧ (K.aFD 3 t).val = s}
  have hFK : F ⊆ K.faces := by
    rintro s ⟨t, _, rfl⟩
    exact (K.aFD 3 t).property.1
  have hFne : F.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨_, t, ht, rfl⟩
  have acbC : ∀ t ∈ F, t.card = 3 := by
    rintro s ⟨t, _, rfl⟩
    exact (K.aFD 3 t).property.2
  obtain ⟨e, he, bgi, s, hs, hes, huniq⟩ :=
    K.acby hdim hK F hFK hFne acbC
  obtain ⟨t, ht, rfl⟩ := hs
  let e' : Edge A := (K.aFD 2).symm ⟨e, he, bgi⟩
  have hmap : e'.val.map (Function.Embedding.subtype _) = e :=
    K.bQX 2 ⟨e, he, bgi⟩
  have het : e'.val ⊆ t.val := by
    apply Finset.map_subset_map.mp
    rw [hmap]
    exact hes
  refine ⟨e', t, ht, het, ?_⟩
  intro u hu heu
  apply (K.aFD 3).injective
  apply Subtype.ext
  apply huniq _ ⟨u, hu, rfl⟩
  change e ⊆ u.val.map (Function.Embedding.subtype _)
  rw [← hmap]
  exact Finset.map_subset_map.mpr heu
theorem acbz (K : SimplicialComplex ℝ E)
    (hdim : Module.finrank ℝ E = 2) (hK : K.faces.Finite) [Fintype K.vertices] :
    LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex).dualMap
      = ⊥ := by
  classical
  let : Qi K.vertices := Classical.decEq _
  let A := K.lJ.toPreAbstractSimplicialComplex
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  have hzero : ∀ t : Triangle A, c (Pi.single t 1) = 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨e, t, ht, het, huniq⟩ :=
      K.acbB hdim hK
        (fun t => c (Pi.single t 1) ≠ 0) hn
    have hsum := f9J A c e
    have hsum' : (∑ u ∈ azV A e, c (Pi.single u 1)) = c (Pi.single t 1) := by
      apply Finset.sum_eq_single t
      · intro u hu hut
        by_contra hnonzero
        have heu : e.val ⊆ u.val := (Finset.mem_filter.mp hu).2
        exact hut (huniq u hnonzero heu)
      · intro htmem
        exact False.elim (htmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, het⟩))
    rw [hsum'] at hsum
    rw [hc] at hsum
    exact ht hsum.symm
  have heq := mVM A c 0 hzero
  simpa using heq
end Geometry.SimplicialComplex
end
section
open Set
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem acbA
    {K A : SimplicialComplex ℝ E} (hAK : A ≤ K)
    {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hA : A.space ∈ 𝓝[K.space] x) :
    s ∈ A.faces := by
  obtain ⟨U, hU, hxU, hUA⟩ := mem_nhdsWithin.mp hA
  obtain ⟨y, hyi, hyU⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      hU ⟨x, hx, hxU⟩
  have hyA : y ∈ A.space :=
    hUA ⟨hyU, K.convexHull_subset_space hs (intrinsicInterior_subset hyi)⟩
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hyA
  exact A.down_closed ht (K.aIr hs (hAK ht) hyi hyt)
    (K.nonempty_of_mem_faces hs)
end Geometry.SimplicialComplex
end
section
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
abbrev rnh (n : ℕ) (b : Module.Basis (Fin (n + 3)) ℝ E) :=
  {Q : E →L[ℝ] ℂ // Function.RightInverse (cWP b) Q ∧
    (bbA n).bVf (fun i => Q (b i))}
noncomputable def abUb (n : ℕ)
    (b : Module.Basis (Fin (n + 3)) ℝ E) :
    rnh n b ≃ₜ koT n b (Real.pi / 2) := by
  let e : rnh n b ≃ₜ
      {Q : (cWP b).gcH //
        (bbA n).bVf (fun i => Q.val (b i))} :=
    { toFun := fun Q => ⟨⟨Q.val, Q.property.1⟩, Q.property.2⟩
      invFun := fun Q => ⟨Q.val.val, Q.val.property, Q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun _ => _) |>.subtype_mk (fun _ => _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun _ => _) }
  exact e.trans (abT7 n b)
abbrev m7F (n : ℕ) (V : Submodule ℝ E)
    (b : Module.Basis (Fin (n + 3)) ℝ V) :=
  {Q : E →L[ℝ] ℂ // Function.RightInverse (V.subtypeL.comp (cWP b)) Q ∧
    (bbA n).bVf (fun i => Q (b i))}
noncomputable def abUc (n : ℕ) (V : Submodule ℝ E)
    (b : Module.Basis (Fin (n + 3)) ℝ V) :
    m7F n V b ≃ₜ
      (koT n b (Real.pi / 2) × (Vᗮ →L[ℝ] ℂ)) :=
  (V.abUd (fun R : V →L[ℝ] ℂ =>
    Function.RightInverse (cWP b) R ∧
      (bbA n).bVf (fun i => R (b i)))).trans
        ((abUb n b).prodCongr (Homeomorph.refl _))
theorem abUa (n : ℕ) (V : Submodule ℝ E)
    (b : Module.Basis (Fin (n + 3)) ℝ V) :
    ContractibleSpace (m7F n V b) := by
  let := abUe n b
    (show Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi from
      ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)
  exact (abUc n V b).contractibleSpace
end PoincareMT.aY.Smoothing
end
section
open Set Metric
open Geometry
namespace PoincareMT.aY
theorem abD5 (ι : Type*) [Fintype ι] :
    ∃ p : Qc (ι → ℝ) (ι → ℝ),
      p.source = univ ∧ p.target = ball 0 2 ∧
      (∀ x, ‖x‖ ≤ 1 → p x = x) ∧
      k7 p p.source ∧ k7 p.symm p.target := by
  obtain ⟨K, btX, ei0⟩ :=
    SimplicialComplex.abD6 (ι → ℝ)
  obtain ⟨D, bJd, hDK, aus⟩ := K.rhx ei0
  have cMK : D.space = univ := hDK.aaN.trans btX
  let e : Qc (ι → ℝ) (ι → ℝ) := OpenPartialHomeomorph.aU7
  have hs (s : Finset (ι → ℝ)) (hs : s ∈ D.faces) :=
    NormedSpace.rhy s (D.indep hs) (aus s hs)
  obtain ⟨p, hps, hpt, hp, aeu, asx, abw⟩ :=
    D.rhz e cMK (fun x _ => bJd x)
      (fun s hs' => (hs s hs').1) (fun s hs' => (hs s hs').2)
  refine ⟨p, hps, hpt, ?_, asx, abw⟩
  intro x hx
  apply hp.rhA aus _ x (cMK.symm ▸ mem_univ x) hx
  intro v hv aB7
  exact (aeu hv).trans (NormedSpace.fwH aB7)
end PoincareMT.aY
end
section
universe u
namespace PoincareMT
noncomputable def fZs.aakr
    {A B : l5.{u}} {C : a8b A B}
    (E : fZs C)
    (foq :
      ∀ (i : Fin C.a4D) (hi : C.kind i = .awG)
        (x : (C.piece i).carrier),
        Subsingleton (Qg A.carrier (E.fZu i hi x))) :
    l6h C E := by
  have groups : ∀ (i : Fin C.a4D), C.kind i = .awG →
      ∀ x : (C.piece i).carrier,
        Subsingleton (Qg (C.piece i).carrier x) := by
    intro i hi x
    let := foq i hi x
    exact (E.l6l i hi x).jW5
  refine
    { pUi := groups
      x7Y := ?_
      l6i := fun i hi => (C.c3e i hi).choose
      pUj := fun i hi => (C.c3e i hi).choose_spec }
  intro i hi
  let : Qm (C.piece i).carrier :=
    connectedSpace_iff_univ.mpr (C.dGD i)
  let : LocallyPathConnectedSpace (C.piece i).carrier :=
    ChartedSpace.locallyPathConnectedSpace (Qe ℝ (Fin 3)) (C.piece i).carrier
  let : Qs (C.piece i).carrier :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  exact l6u
    (C.piece i).carrier (groups i hi)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure eOt : Prop where
  components : ∀ (G54 : dBp.{u}),
    ∀ {A B : l5.{u}}
      (C : a8b A B)
      (E : fZs C)
      (_hE : E = Classical.choice (G54.effects C)),
      (foq :
        ∀ (i : Fin C.a4D) (hi : C.kind i = .awG),
          ∀ x : (C.piece i).carrier,
            Subsingleton (Qg A.carrier
              (E.fZu i hi x))) →
      Nonempty (l6h C E)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A B : l5.{u}}
section mBu
variable
  (c : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    e8 A.carrier ∞)
  {U : Set A.carrier} {a : ℝ} (ha : 0 < a)
  (hc : c.source = Set.univ ×ˢ Set.Ioo (-a) a)
  (bHC : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-a) a, z.2 ≠ 0 → c z ∈ U)
include ha hc bHC
theorem aaka :
    U ∪ brF c = U ∪ c.target := by
  apply Set.Subset.antisymm
  · exact Set.union_subset_union_right U (qIX c ha hc)
  · rintro x (hx | hx)
    · exact Or.inl hx
    · let z := c.symm x
      have hz : z ∈ Set.univ ×ˢ Set.Ioo (-a) a := hc ▸ c.map_target hx
      have hzx : c z = x := c.toPartialEquiv.right_inv hx
      by_cases hz0 : z.2 = 0
      · exact Or.inr ⟨z, ⟨Set.mem_univ _, hz0⟩, hzx⟩
      · exact Or.inl (hzx ▸ bHC z hz hz0)
theorem aaj7 (hU : IsOpen U) :
    IsOpen (U ∪ brF c) := by
  rw [aaka c ha hc bHC]
  exact hU.union c.open_target
end mBu
variable
  (cA : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    e8 A.carrier ∞)
  (cB : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
    e8 B.carrier ∞)
  {U : Set A.carrier} {V : Set B.carrier}
  (E : ak4 A B U V)
noncomputable def dXk (x : A.carrier) : B.carrier := by
  classical
  exact if x ∈ brF cA then cB (cA.symm x) else E.map x
theorem gQw {x : A.carrier}
    (hx : x ∉ brF cA) :
    dXk cA cB E x = E.map x := by
  classical
  simp only [dXk, if_neg hx]
variable {a : ℝ} (ha : 0 < a)
  (hcA : cA.source = Set.univ ×ˢ Set.Ioo (-a) a)
  (hcB : cB.source = Set.univ ×ˢ Set.Ioo (-a) a)
  (hUA : Disjoint U (brF cA))
  (hVB : Disjoint V (brF cB))
  (eBl : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-a) a, z.2 ≠ 0 → cA z ∈ U)
  (mCA : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-a) a, z.2 ≠ 0 → cB z ∈ V)
  (hmatch : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-a) a, z.2 ≠ 0 → E.map (cA z) = cB z)
include ha hcA hmatch in
theorem kbF {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-a) a) :
    dXk cA cB E (cA z) = cB z := by
  classical
  have hsource : z ∈ cA.source := hcA.symm ▸ hz
  by_cases hz0 : z.2 = 0
  · have agO := (qIY cA ha hcA hsource).mpr hz0
    simp only [dXk, if_pos agO]
    have hleft : cA.symm (cA z) = z := cA.toPartialEquiv.left_inv hsource
    rw [hleft]
  · rw [gQw cA cB E
      (fun h => hz0 ((qIY cA ha hcA hsource).mp h))]
    exact hmatch z hz hz0
include ha hcA hmatch in
theorem aakb {x : A.carrier} (hx : x ∈ cA.target) :
    dXk cA cB E x = cB (cA.symm x) := by
  have hz : cA.symm x ∈ Set.univ ×ˢ Set.Ioo (-a) a := hcA ▸ cA.map_target hx
  have h := kbF cA cB E ha hcA hmatch hz
  have hright : cA (cA.symm x) = x := cA.toPartialEquiv.right_inv hx
  rwa [hright] at h
include eBl hmatch in
theorem qKY
    (z : e8) (hz : z ∈ Set.univ ×ˢ Set.Ioo (-a) a)
    (hz0 : z.2 ≠ 0) : (bYu E).map (cB z) = cA z := by
  change E.inverse (cB z) = cA z
  rw [← hmatch z hz hz0]
  exact E.tA (eBl z hz hz0)
include ha hcA hcB hUA hmatch in
theorem qKZ :
    Set.MapsTo (dXk cA cB E)
      (U ∪ brF cA) (V ∪ brF cB) := by
  rintro x (hx | hx)
  · rw [gQw cA cB E
      (Set.disjoint_left.mp hUA hx)]
    exact Or.inl (E.aoi.subset (Set.mem_image_of_mem _ hx))
  · obtain ⟨z, hz, rfl⟩ := hx
    have hsource : z ∈ Set.univ ×ˢ Set.Ioo (-a) a :=
      hcA ▸ iLv cA ha hcA hz
    rw [kbF cA cB E ha hcA hmatch hsource]
    exact Or.inr ⟨z, hz, rfl⟩
include ha hcA hcB hUA hVB eBl hmatch in
theorem qK0 :
    Set.LeftInvOn (dXk cB cA (bYu E))
      (dXk cA cB E) (U ∪ brF cA) := by
  rintro x (hx | hx)
  · have hy : E.map x ∈ V := E.aoi.subset (Set.mem_image_of_mem _ hx)
    rw [gQw cA cB E (Set.disjoint_left.mp hUA hx),
      gQw cB cA (bYu E) (Set.disjoint_left.mp hVB hy)]
    exact E.tA hx
  · obtain ⟨z, hz, rfl⟩ := hx
    have hsource : z ∈ Set.univ ×ˢ Set.Ioo (-a) a :=
      hcA ▸ iLv cA ha hcA hz
    rw [kbF cA cB E ha hcA hmatch hsource,
      kbF cB cA (bYu E) ha hcB
        (qKY cA cB E eBl hmatch) hsource]
include ha hcA hcB hUA hmatch in
theorem qK1 (hU : IsOpen U) :
    Qo (𝓡 3) (𝓡 3) ∞ (dXk cA cB E)
      (U ∪ brF cA) := by
  have hlocal : Qo (𝓡 3) (𝓡 3) ∞
      (fun x => cB (cA.symm x)) cA.target := by
    apply cB.contMDiffOn_toFun.comp cA.contMDiffOn_invFun
    intro x hx
    rw [hcB, ← hcA]
    exact cA.map_target hx
  rintro x (hx | hx)
  · apply ContMDiffAt.contMDiffWithinAt
    apply (E.agA.contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy
    exact gQw cA cB E (Set.disjoint_left.mp hUA hy)
  · have htarget : x ∈ cA.target := qIX cA ha hcA hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (hlocal.contMDiffAt (cA.open_target.mem_nhds htarget)).congr_of_eventuallyEq
    filter_upwards [cA.open_target.mem_nhds htarget] with y hy
    exact aakb cA cB E ha hcA hmatch hy
noncomputable def aaj6 (hU : IsOpen U) (hV : IsOpen V) :
    ak4 A B (U ∪ brF cA)
      (V ∪ brF cB) := by
  let f := dXk cA cB E
  let g := dXk cB cA (bYu E)
  have hmatch' := qKY cA cB E eBl hmatch
  have hf := qKZ cA cB E ha hcA hcB hUA hmatch
  have hg := qKZ cB cA (bYu E)
    ha hcB hcA hVB hmatch'
  have hleft := qK0 cA cB E
    ha hcA hcB hUA hVB eBl hmatch
  have hright := qK0 cB cA (bYu E)
    ha hcB hcA hVB hUA mCA hmatch'
  exact {
    map := f
    inverse := g
    aoi := Set.Subset.antisymm (Set.image_subset_iff.mpr hf)
      (fun y hy => ⟨g y, hg hy, hright hy⟩)
    axZ := Set.Subset.antisymm (Set.image_subset_iff.mpr hg)
      (fun x hx => ⟨f x, hf hx, hleft hx⟩)
    tA := hleft
    z7 := hright
    agA := qK1 cA cB E ha hcA hcB hUA hmatch hU
    yF := qK1 cB cA (bYu E)
      ha hcB hcA hVB hmatch' hV }
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff NNReal
namespace PoincareMT.M38
noncomputable def cLp (h x : cZ) : cZ :=
  bpo x • h
theorem kaN (h x : cZ) (hx : 1 ≤ ‖x‖) :
    cLp h x = 0 := by
  simp only [cLp, kaO x hx, zero_smul]
theorem qHr (h : cZ → cZ) {a : ℝ≥0}
    (hh : Qp a h (Metric.closedBall 0 1)) (hzero : h 0 = 0)
    (x : cZ) (hx : ‖x‖ ≤ 1) : ‖h x‖ ≤ a := by
  have hx' : x ∈ Metric.closedBall 0 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have h0 : (0 : cZ) ∈ Metric.closedBall 0 1 := by simp
  have hb := hh.dist_le_mul x hx' 0 h0
  rw [hzero, dist_zero_right, dist_zero_right] at hb
  calc
    ‖h x‖ ≤ (a : ℝ) * ‖x‖ := hb
    _ ≤ (a : ℝ) * 1 := mul_le_mul_of_nonneg_left hx a.property
    _ = a := mul_one _
theorem aacd (h : cZ → cZ)
    {a : ℝ≥0} (hh : Qp a h (Metric.closedBall 0 1)) (hzero : h 0 = 0)
    (x y : cZ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    dist (cLp (h x) x) (cLp (h y) y) ≤
      (a * (bQG + 1) : ℝ≥0) * dist x y := by
  have hx' : x ∈ Metric.closedBall 0 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hy' : y ∈ Metric.closedBall 0 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have qHs := hh.dist_le_mul x hx' y hy'
  have eW9 := mAU.dist_le_mul x y
  simp only [dist_eq_norm, Real.norm_eq_abs] at qHs eW9
  have hby : |bpo y| ≤ 1 := by
    rw [abs_of_nonneg bpo.nonneg]
    exact bpo.le_one
  have hdecomp : cLp (h x) x - cLp (h y) y =
      (bpo x - bpo y) • h x +
        bpo y • (h x - h y) := by
    simp only [cLp, sub_smul, smul_sub]
    abel
  calc
    dist (cLp (h x) x) (cLp (h y) y) =
        ‖(bpo x - bpo y) • h x +
          bpo y • (h x - h y)‖ := by rw [dist_eq_norm, hdecomp]
    _ ≤ |bpo x - bpo y| * ‖h x‖ +
        |bpo y| * ‖h x - h y‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le
        ((bpo x - bpo y) • h x)
        (bpo y • (h x - h y))
    _ ≤ ((bQG : ℝ) * ‖x - y‖) * a +
        1 * ((a : ℝ) * ‖x - y‖) := by
      exact add_le_add
        (mul_le_mul eW9 (qHr h hh hzero x hx)
          (norm_nonneg _) (by positivity))
        (mul_le_mul hby qHs (norm_nonneg _) (by positivity))
    _ = (a * (bQG + 1) : ℝ≥0) * dist x y := by
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, dist_eq_norm]
      ring
theorem qHt (h : cZ → cZ)
    {a : ℝ≥0} (hh : Qp a h (Metric.closedBall 0 1)) (hzero : h 0 = 0)
    (x y : cZ) (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) :
    dist (cLp (h x) x) (cLp (h y) y) ≤
      (a * (bQG + 1) : ℝ≥0) * dist x y := by
  have hby := kaO y hy
  have eW9 := mAU.dist_le_mul x y
  rw [hby, dist_zero_right, Real.norm_eq_abs] at eW9
  calc
    dist (cLp (h x) x) (cLp (h y) y) =
        |bpo x| * ‖h x‖ := by
      rw [kaN (h y) y hy, dist_zero_right]
      exact norm_smul _ _
    _ ≤ ((bQG : ℝ) * dist x y) * a :=
      mul_le_mul eW9 (qHr h hh hzero x hx)
        (norm_nonneg _) (by positivity)
    _ ≤ (a * (bQG + 1) : ℝ≥0) * dist x y := by
      simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
      calc
        ((bQG : ℝ) * dist x y) * a =
            ((a : ℝ) * bQG) * dist x y := by ring
        _ ≤ ((a : ℝ) * (bQG + 1)) * dist x y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) a.property)
            dist_nonneg
theorem aace (h : cZ → cZ)
    {a : ℝ≥0} (hh : Qp a h (Metric.closedBall 0 1)) (hzero : h 0 = 0) :
    LipschitzWith (a * (bQG + 1))
      (fun x => cLp (h x) x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : ‖x‖ ≤ 1
  · by_cases hy : ‖y‖ ≤ 1
    · exact aacd h hh hzero x y hx hy
    · exact qHt h hh hzero x y hx (le_of_not_ge hy)
  · by_cases hy : ‖y‖ ≤ 1
    · simpa only [dist_comm] using
        qHt h hh hzero y x hy (le_of_not_ge hx)
    · rw [kaN (h x) x (le_of_not_ge hx),
        kaN (h y) y (le_of_not_ge hy), dist_self]
      positivity
theorem aacf (h : cZ → cZ)
    (hh : Qq ℝ ∞ h (Metric.ball 0 2)) :
    ContDiff ℝ ∞ (fun x => cLp (h x) x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < 2
  · have hx' : x ∈ Metric.ball 0 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact mAV.contDiffAt.smul
      (hh.contDiffAt (Metric.isOpen_ball.mem_nhds hx'))
  · have hx' : 1 < ‖x‖ := by linarith
    have iJ : ∀ᶠ y : cZ in 𝓝 x, 1 < ‖y‖ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hx'
    exact (contDiffAt_const (c := (0 : cZ))).congr_of_eventuallyEq
      (iJ.mono fun y hy => kaN (h y) y hy.le)
noncomputable def eBb (h : cZ → cZ)
    (δ : ℝ) (x : cZ) : cZ :=
  δ⁻¹ • h (δ • x)
theorem aacg (h : cZ → cZ)
    (δ : ℝ) (hzero : h 0 = 0) : eBb h δ 0 = 0 := by
  simp only [eBb, smul_zero, hzero]
theorem aach (h : cZ → cZ)
    (δ : ℝ) {U : Set cZ} (hh : Qq ℝ ∞ h U)
    (hU : ∀ x : cZ, ‖x‖ < 2 → δ • x ∈ U) :
    Qq ℝ ∞ (eBb h δ) (Metric.ball 0 2) := by
  apply ContDiffOn.const_smul
  exact hh.comp (contDiff_id.const_smul δ).contDiffOn (fun x hx => hU x (by
    simpa only [Metric.mem_ball, dist_zero_right] using hx))
theorem aaci (h : cZ → cZ)
    (δ : ℝ) (hδ : 0 < δ) {a : ℝ≥0} {V : Set cZ}
    (hh : Qp a h V)
    (hV : ∀ x : cZ, ‖x‖ < 2 → δ • x ∈ V) :
    Qp a (eBb h δ) (Metric.closedBall 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' : ‖x‖ < 2 := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hx
    linarith
  have hy' : ‖y‖ < 2 := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hy
    linarith
  have hb := hh.dist_le_mul (δ • x) (hV x hx') (δ • y) (hV y hy')
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at hb
  calc
    dist (eBb h δ x) (eBb h δ y) =
        δ⁻¹ * ‖h (δ • x) - h (δ • y)‖ := by
      simp only [eBb, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
    _ ≤ δ⁻¹ * ((a : ℝ) * (δ * ‖x - y‖)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hδ.le)
    _ = a * dist x y := by
      rw [dist_eq_norm]
      field_simp [hδ.ne']
theorem aacj (h : cZ → cZ)
    (δ : ℝ) (hδ : 0 < δ) {a : ℝ≥0} (hh : LipschitzWith a h) :
    LipschitzWith a (fun x => δ • h (δ⁻¹ • x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := hh.dist_le_mul (δ⁻¹ • x) (δ⁻¹ • y)
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hδ)] at hb
  calc
    dist (δ • h (δ⁻¹ • x)) (δ • h (δ⁻¹ • y)) =
        δ * ‖h (δ⁻¹ • x) - h (δ⁻¹ • y)‖ := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    _ ≤ δ * ((a : ℝ) * (δ⁻¹ * ‖x - y‖)) :=
      mul_le_mul_of_nonneg_left hb hδ.le
    _ = a * dist x y := by
      rw [dist_eq_norm]
      field_simp [hδ.ne']
theorem aack (h : cZ → cZ)
    (δ : ℝ) (hδ : 0 < δ) (x : cZ) :
    δ • cLp (eBb h δ (δ⁻¹ • x)) (δ⁻¹ • x) =
      bpo (δ⁻¹ • x) • h x := by
  simp only [cLp, eBb, smul_smul,
    mul_inv_cancel₀ hδ.ne', one_smul]
  congr 1
  field_simp [hδ.ne']
theorem aacl (f : cZ → cZ)
    {U : Set cZ} (hU : IsOpen U) (h0U : (0 : cZ) ∈ U)
    (hf : Qq ℝ ∞ f U) (hf0 : f 0 = 0)
    (hf' : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ cZ)
    (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∃ e : Diffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞,
        (∀ x, e x = x + bpo (δ⁻¹ • x) • (f x - x)) ∧
        (∀ x, ‖x‖ ≤ δ / 2 → e x = f x) ∧
        (∀ x, δ ≤ ‖x‖ → e x = x) := by
  let h : cZ → cZ := fun x => f x - x
  have hzero : h 0 = 0 := by simp only [h, hf0, sub_zero]
  have hsmooth : Qq ℝ ∞ h U := hf.sub contDiff_id.contDiffOn
  have hstrict : HasStrictFDerivAt h (0 : cZ →L[ℝ] cZ) 0 := by
    have hs := (hf.contDiffAt (hU.mem_nhds h0U)).hasStrictFDerivAt (by simp)
    rw [hf'] at hs
    simpa only [h, id_eq, sub_self] using
      hs.fun_sub (hasStrictFDerivAt_id (𝕜 := ℝ) 0)
  let a : ℝ≥0 := 1 / (2 * (bQG + 1))
  have ha : 0 < a := by dsimp only [a]; positivity
  have cQ : a * (bQG + 1) < 1 := by
    dsimp only [a]
    have hK : bQG + 1 ≠ 0 := by positivity
    have heq : (1 : ℝ≥0) / (2 * (bQG + 1)) *
        (bQG + 1) = 1 / 2 := by field_simp [hK]
    rw [heq]
    norm_num
  obtain ⟨V, hV, zO⟩ := hstrict.exists_lipschitzOnWith_of_nnnorm_lt a (by simpa using ha)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds h0U) hV)
  let δ : ℝ := min (r / 4) (R / 2)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδR : δ < R := (min_le_right _ _).trans_lt (by linarith)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have abK : ∀ x : cZ, ‖x‖ < 2 → δ • x ∈ U ∩ V := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact (mul_lt_mul_of_pos_left hx hδ).trans (by linarith)
  let H : cZ → cZ := eBb h δ
  have hH0 : H 0 = 0 := aacg h δ hzero
  have hHs : Qq ℝ ∞ H (Metric.ball 0 2) :=
    aach h δ hsmooth (fun x hx => (abK x hx).1)
  have hHl : Qp a H (Metric.closedBall 0 1) :=
    aaci h δ hδ zO (fun x hx => (abK x hx).2)
  let Q : cZ → cZ := fun x => cLp (H x) x
  have hQs : ContDiff ℝ ∞ Q := aacf H hHs
  have hQl : LipschitzWith (a * (bQG + 1)) Q :=
    aace H hHl hH0
  let g : cZ → cZ := fun x => δ • Q (δ⁻¹ • x)
  have hgs : ContDiff ℝ ∞ g := (hQs.comp (contDiff_id.const_smul δ⁻¹)).const_smul δ
  have hgl : LipschitzWith (a * (bQG + 1)) g :=
    aacj Q δ hδ hQl
  let e := mAW g hgl cQ hgs
  have he : ∀ x, e x = x + bpo (δ⁻¹ • x) • (f x - x) := by
    intro x
    rw [aacm]
    exact congrArg (fun y => x + y) (aack h δ hδ x)
  refine ⟨δ, hδ, hδR, e, he, ?_, ?_⟩
  · intro x hx
    have hinner : ‖δ⁻¹ • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      calc
        δ⁻¹ * ‖x‖ ≤ δ⁻¹ * (δ / 2) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hδ.le)
        _ = 1 / 2 := by field_simp [hδ.ne']
    rw [he, qHu _ hinner, one_smul]
    abel
  · intro x hx
    have o9 : 1 ≤ ‖δ⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      calc
        1 = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ δ⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hδ.le)
    rw [he, kaO _ o9, zero_smul, add_zero]
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped ContDiff
namespace PoincareMT.M38
noncomputable def cUO (t : ℝ) : ℝ :=
  Real.smoothTransition (32 * t ^ 2 - 1)
noncomputable def bYt (k t : ℝ) : ℝ :=
  cUO t * t + (1 - cUO t) * (k * t / (1 - t))
theorem qGZ {t : ℝ} (ht : |t| ≤ 1 / 8) : cUO t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := abs_le.mp ht
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 8 - t)
    (by linarith : 0 ≤ 1 / 8 + t)]
theorem qG0 {t : ℝ} (ht : 1 / 4 ≤ |t|) : cUO t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_abs t, sq_nonneg (|t| - 1 / 4)]
theorem gPD (k : ℝ) {t : ℝ} (ht : |t| ≤ 1 / 8) :
    bYt k t = k * t / (1 - t) := by
  rw [bYt, qGZ ht]
  ring
theorem eAY (k : ℝ) {t : ℝ} (ht : 1 / 4 ≤ |t|) :
    bYt k t = t := by
  rw [bYt, qG0 ht]
  ring
theorem mAF : ContDiff ℝ ∞ cUO :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)
theorem fr1 (k : ℝ) : ContDiff ℝ ∞ (bYt k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t < 1 / 2
  · have hne : 1 - t ≠ 0 := by linarith
    exact (mAF.contDiffAt.mul contDiffAt_id).add
      ((contDiffAt_const.sub mAF.contDiffAt).mul
        ((contDiffAt_const.mul contDiffAt_id).div
          (contDiffAt_const.sub contDiffAt_id) hne))
  · apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds (show 1 / 4 < t by linarith)] with s hs
    exact eAY k (le_trans (le_of_lt hs) (le_abs_self s))
theorem qG1 (t : ℝ) :
    HasDerivAt cUO
      (64 * t * deriv Real.smoothTransition (32 * t ^ 2 - 1)) t := by
  have hST : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h := ((hST.differentiable (by simp))
    (32 * t ^ 2 - 1)).hasDerivAt.comp t
      ((((hasDerivAt_id t).pow 2).const_mul 32).sub_const 1)
  convert h using 1 <;> first | rfl | (simp only [id_eq, Pi.pow_apply]; ring)
theorem aabu (k : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    deriv (bYt k) t =
      cUO t + (1 - cUO t) * (k / (1 - t) ^ 2) +
        64 * deriv Real.smoothTransition (32 * t ^ 2 - 1) * t ^ 2 *
          ((1 - t - k) / (1 - t)) := by
  have hne : 1 - t ≠ 0 := by linarith
  have hr : HasDerivAt (fun s : ℝ => k * s / (1 - s)) (k / (1 - t) ^ 2) t := by
    convert ((hasDerivAt_id t).const_mul k).div
      ((hasDerivAt_const t 1).sub (hasDerivAt_id t)) hne using 1 <;>
        first | rfl | (simp only [id_eq, Pi.sub_apply]; field_simp [hne]; ring)
  have hq := qG1 t
  have h := (hq.mul (hasDerivAt_id t)).add
    (((hasDerivAt_const t 1).sub hq).mul hr)
  change HasDerivAt (bYt k) _ t at h
  rw [h.deriv]
  simp only [id_eq, Pi.sub_apply, mul_one, zero_sub]
  field_simp [hne]
  ring
theorem qG2 {k : ℝ} (hk : 0 < k) (hk2 : k ≤ 1 / 2) (t : ℝ) :
    0 < deriv (bYt k) t := by
  by_cases ht : t < 1 / 2
  · rw [aabu k ht]
    have hq0 : 0 ≤ cUO t := Real.smoothTransition.nonneg _
    have hq1 : cUO t ≤ 1 := Real.smoothTransition.le_one _
    have hden : 0 < 1 - t := by linarith
    have d5D : 0 < k / (1 - t) ^ 2 := div_pos hk (sq_pos_of_pos hden)
    have hmain : 0 < cUO t +
        (1 - cUO t) * (k / (1 - t) ^ 2) := by
      by_cases hq : cUO t = 1
      · rw [hq]
        norm_num
      · have hq' : 0 < 1 - cUO t := by
          rcases hq1.eq_or_lt with h | h
          · exact False.elim (hq h)
          · exact sub_pos.mpr h
        exact add_pos_of_nonneg_of_pos hq0 (mul_pos hq' d5D)
    apply add_pos_of_pos_of_nonneg hmain
    have hderiv : 0 ≤ deriv Real.smoothTransition (32 * t ^ 2 - 1) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hnum : 0 ≤ 1 - t - k := by linarith
    positivity
  · have h : HasDerivAt (bYt k) 1 t := by
      apply (hasDerivAt_id t).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioi.mem_nhds (show 1 / 4 < t by linarith)] with s hs
      exact eAY k (le_trans (le_of_lt hs) (le_abs_self s))
    rw [h.deriv]
    norm_num
theorem mzt {k : ℝ} (hk : 0 < k) (hk2 : k ≤ 1 / 2) :
    StrictMono (bYt k) :=
  strictMono_of_deriv_pos (qG2 hk hk2)
theorem aabv (k : ℝ) : Function.Surjective (bYt k) := by
  intro y
  let a : ℝ := min y (-1)
  let b : ℝ := max y 1
  have ha : a ≤ -1 := min_le_right _ _
  have hb : 1 ≤ b := le_max_right _ _
  have hay : a ≤ y := min_le_left _ _
  have hyb : y ≤ b := le_max_left _ _
  have hfa : bYt k a = a := eAY k (by
    rw [abs_of_nonpos (by linarith : a ≤ 0)]
    linarith)
  have hfb : bYt k b = b := eAY k (by
    rw [abs_of_nonneg (by linarith : 0 ≤ b)]
    linarith)
  obtain ⟨t, _, hty⟩ := intermediate_value_Icc (hay.trans hyb)
    (fr1 k).continuous.continuousOn
      (show y ∈ Set.Icc (bYt k a) (bYt k b) by
        rw [hfa, hfb]
        exact ⟨hay, hyb⟩)
  exact ⟨t, hty⟩
noncomputable def efD (k : ℝ) (hk : 0 < k) (hk2 : k ≤ 1 / 2) : ℝ ≃o ℝ :=
  (mzt hk hk2).orderIsoOfSurjective _ (aabv k)
@[simp] theorem qG3 (k : ℝ) (hk : 0 < k) (hk2 : k ≤ 1 / 2) (t : ℝ) :
    efD k hk hk2 t = bYt k t := rfl
theorem iKr {k : ℝ} (hk : 0 < k) (hk2 : k ≤ 1 / 2) :
    ContDiff ℝ ∞ (efD k hk hk2).symm := by
  apply (efD k hk hk2).toHomeomorph.contDiff_symm_deriv
    (fun t => (qG2 hk hk2 t).ne')
    (fun t => ((fr1 k).differentiable (by simp) t).hasDerivAt)
    (fr1 k)
@[simp] theorem j98 (k : ℝ) (hk : 0 < k) (hk2 : k ≤ 1 / 2) :
    efD k hk hk2 0 = 0 := by
  rw [qG3, gPD k (by norm_num : |(0 : ℝ)| ≤ 1 / 8)]
  norm_num
@[simp] theorem z7r (k : ℝ) (hk : 0 < k) (hk2 : k ≤ 1 / 2) :
    efD k hk hk2 1 = 1 :=
  eAY k (by norm_num)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
local notation "mq" => (Quotient.mk (cDR phi) :
  aVW → aSY phi)
noncomputable def kbu (b0 : auS)
    (q : aSY phi) : aZ × auS :=
  (aAq (efR phi
    (dW6 b0 (bGS phi q)) q).val, bGS phi q)
noncomputable def efS (b0 : auS)
    (p : aZ × auS) : aSY phi :=
  mq (ccN (p.1, dW6 b0 p.2))
theorem mCq (b0 : auS)
    (p : aZ × auS) :
    bGS phi (efS phi b0 p) = p.2 := by
  rw [efS, iLR, fsv]
  exact mz2 b0 p.2
theorem aajo (b0 : auS)
    (q : aSY phi) :
    efS phi b0 (kbu phi b0 q) = q := by
  let s := dW6 b0 (bGS phi q)
  let x := efR phi s q
  have hx : a3p x = s :=
    mCm phi s q (mz2 b0 _).symm
  change mq (ccN (aAq x.val, s)) = q
  rw [← hx, iLO]
  exact mCn phi s q
theorem qKJ (b0 : auS)
    (p : aZ × auS) :
    kbu phi b0 (efS phi b0 p) = p := by
  apply Prod.ext
  · change aAq (efR phi
      (dW6 b0 (bGS phi (efS phi b0 p)))
      (efS phi b0 p)).val = p.1
    rw [mCq]
    have hx : efR phi (dW6 b0 p.2)
        (efS phi b0 p) =
          ccN (p.1, dW6 b0 p.2) :=
      qKP phi rfl (fsv _)
    rw [hx, kbw]
  · exact mCq phi b0 p
theorem aajp (b0 : auS) :
    Qo (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ (kbu phi b0)
      (bGS phi ⁻¹' eZB b0) := by
  have hs : Qo (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun q => dW6 b0 (bGS phi q))
      (bGS phi ⁻¹' eZB b0) :=
    (qFA b0).comp (mCp phi).contMDiffOn
      (fun _ hq => hq)
  have hn := aajH phi
    ((qFz b0).preimage (qKI phi)) hs
    (fun q _ => (mz2 b0 (bGS phi q)).symm)
  have hd : ContMDiff (𝓡 3) (𝓡 2) ∞
      (fun x : aVW => aAq x.val) :=
    f4U.comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  exact (hd.comp_contMDiffOn hn).prodMk (mCp phi).contMDiffOn
theorem aajq (b0 : auS) :
    Qo ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (efS phi b0)
      (Set.univ ×ˢ eZB b0) := by
  have hs : Qo ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : aZ × auS => dW6 b0 p.2)
      (Set.univ ×ˢ eZB b0) :=
    (qFA b0).comp contMDiff_snd.contMDiffOn (fun _ hp => hp.2)
  exact (qKN phi).comp_contMDiffOn
    (qKM.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hs))
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (A : l5.{u}) (O : Set A.carrier)
def efQ (x y : A.carrier) : Prop :=
  ∃ e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
    e x = y ∧ ∀ z : A.carrier, z ∉ O → e z = z
theorem aahS (x : A.carrier) : efQ A O x x :=
  ⟨Diffeomorph.refl (𝓡 3) A.carrier ∞, rfl, fun _ _ => rfl⟩
variable {A O}
theorem efQ.symm {x y : A.carrier} (h : efQ A O x y) :
    efQ A O y x := by
  obtain ⟨e, hxy, hfix⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · rw [← hxy, e.symm_apply_apply]
  · intro z hz
    apply e.injective
    change e (e.symm z) = e z
    rw [e.apply_symm_apply, hfix z hz]
theorem efQ.trans {x y z : A.carrier}
    (hxy : efQ A O x y) (hyz : efQ A O y z) :
    efQ A O x z := by
  obtain ⟨e, he, a4o⟩ := hxy
  obtain ⟨f, hf, byU⟩ := hyz
  refine ⟨e.trans f, ?_, ?_⟩
  · change f (e x) = z
    rw [he, hf]
  · intro p hp
    change f (e p) = p
    rw [a4o p hp, byU p hp]
theorem qKg (hO : IsOpen O)
    (p : A.carrier) (hp : p ∈ O) :
    ∃ V : Set A.carrier, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧
      ∀ q ∈ V, efQ A O p q := by
  obtain ⟨B, hcenter, himage, _⟩ := qIV A p hO hp
  obtain ⟨r, hr, aR1⟩ := aacy B
  let a : ℝ := min r 1
  have ha : 0 < a := lt_min hr (by norm_num)
  have ha2 : a ≤ 2 := (min_le_right r 1).trans (by norm_num)
  have cQ : Metric.ball (0 : cZ) a ⊆ Metric.ball 0 2 :=
    Metric.ball_subset_ball ha2
  have hopen : IsOpen (B.map '' Metric.ball 0 a) := by
    have h := B.open_embedding.isOpenMap
      (Subtype.val ⁻¹' Metric.ball 0 a)
      (Metric.isOpen_ball.preimage continuous_subtype_val)
    have heq : (fun z : Metric.ball (0 : cZ) 2 => B.map z.val) ''
        (Subtype.val ⁻¹' Metric.ball 0 a) = B.map '' Metric.ball 0 a := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.val, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, cQ hz⟩, hz, rfl⟩
    rwa [heq] at h
  refine ⟨B.map '' Metric.ball 0 a, hopen, ?_,
    (Set.image_mono cQ).trans himage, ?_⟩
  · rw [← hcenter]
    exact Set.mem_image_of_mem B.map (Metric.mem_ball_self ha)
  · rintro q ⟨v, hv, rfl⟩
    have aB7 : ‖v‖ < r := by
      have hv' : ‖v‖ < a := by
        simpa only [Metric.mem_ball, dist_zero_right] using hv
      exact hv'.trans_le (min_le_left r 1)
    obtain ⟨e, he, hfix⟩ := aR1 v aB7
    refine ⟨e, ?_, fun z hz => hfix z (fun h => hz (himage h))⟩
    rwa [hcenter] at he
theorem aahT (hO : IsOpen O) (x : A.carrier) :
    IsOpen {y : O | efQ A O x y.val} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨V, hV, hyV, _, aJy⟩ :=
    qKg hO y.val y.property
  refine Filter.mem_of_superset
    ((hV.preimage (continuous_subtype_val : Qk (Subtype.val : O → A.carrier))).mem_nhds
      hyV) ?_
  intro z hz
  exact hy.trans (aJy z.val hz)
theorem aahU (hO : IsOpen O) (x : A.carrier) :
    Qt {y : O | efQ A O x y.val} := by
  refine ⟨isOpen_compl_iff.mp ?_, aahT hO x⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨V, hV, hyV, _, aJy⟩ :=
    qKg hO y.val y.property
  refine Filter.mem_of_superset
    ((hV.preimage (continuous_subtype_val : Qk (Subtype.val : O → A.carrier))).mem_nhds
      hyV) ?_
  intro z hz aahV
  exact hy (aahV.trans (aJy z.val hz).symm)
theorem aahW (hO : IsOpen O)
    (x : A.carrier) (hx : x ∈ O) (y : A.carrier)
    (hy : y ∈ connectedComponentIn O x) :
    ∃ e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
      e x = y ∧ ∀ z : A.carrier, z ∉ O → e z = z := by
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  exact (aahU hO x).connectedComponent_subset
    (aahS A O x) hq
theorem qIW (hO : IsOpen O) (hconn : IsPreconnected O)
    (x : A.carrier) (hx : x ∈ O) (y : A.carrier) (hy : y ∈ O) :
    ∃ e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
      e x = y ∧ ∀ z : A.carrier, z ∉ O → e z = z :=
  aahW hO x hx y
    ((hconn.connectedComponentIn hx).symm ▸ hy)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
theorem qKi (B : ahm A)
    {O : Set A.carrier} (hO : IsOpen O) (hp : B.map 0 ∈ O) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ B.map '' Metric.ball 0 r ⊆ O := by
  have hc : ContinuousAt B.map 0 :=
    (B.agA.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simp))).continuousAt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hc.preimage_mem_nhds (hO.mem_nhds hp))
  refine ⟨min r 1, lt_min hr (by norm_num), min_le_right _ _, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hball (Metric.ball_subset_ball (min_le_left r 1) hx)
theorem aafh (B D : ahm A)
    (hBD : Disjoint (B.map '' Metric.ball (0 : cZ) 2)
      (D.map '' Metric.ball (0 : cZ) 2))
    {O : Set A.carrier} (hO : IsOpen O) (hB : B.map 0 ∈ O) (hD : D.map 0 ∈ O) :
    ∃ e : Diffeomorph (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
    ∃ c d : ℝ, 0 < c ∧ c < 1 ∧ 0 < d ∧ d < 1 ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 → e (B.map x) = B.map (c • x)) ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 → e (D.map x) = D.map (d • x)) ∧
      e '' (B.map '' Metric.closedBall 0 (5 / 4) ∪
        D.map '' Metric.closedBall 0 (5 / 4)) ⊆ O ∧
      (∀ x : A.carrier, x ∉ B.map '' Metric.closedBall 0 (3 / 2) ∪
        D.map '' Metric.closedBall 0 (3 / 2) → e x = x) := by
  obtain ⟨r, hr, hr1, hrO⟩ := qKi B hO hB
  obtain ⟨s, hs, hs1, hsO⟩ := qKi D hO hD
  obtain ⟨eB, c, hc, hc1, _, heB, cUu, eZX, _⟩ := mBv B r hr
  obtain ⟨eD, d, hd, hd1, _, heD, himD, mB8, _⟩ := mBv D s hs
  have qKj {x : A.carrier} (hx : x ∈ B.map '' Metric.ball 0 2) :
      x ∉ D.map '' Metric.closedBall 0 (3 / 2) := by
    intro hxD
    exact Set.disjoint_left.mp hBD hx
      ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num))) hxD)
  have qKk {x : A.carrier} (hx : x ∈ D.map '' Metric.ball 0 2) :
      x ∉ B.map '' Metric.closedBall 0 (3 / 2) := by
    intro hxB
    exact Set.disjoint_left.mp hBD
      ((Set.image_mono (Metric.closedBall_subset_ball (by norm_num))) hxB) hx
  let e := eB.trans eD
  refine ⟨e, c, d, hc, hc1, hd, hd1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hcx : c • x ∈ Metric.ball (0 : cZ) 2 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      nlinarith [norm_nonneg x]
    change eD (eB (B.map x)) = B.map (c • x)
    rw [heB x hx, mB8 _ (qKj (Set.mem_image_of_mem B.map hcx))]
  · intro x hx
    have apn : x ∈ Metric.ball (0 : cZ) 2 := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
    change eD (eB (D.map x)) = D.map (d • x)
    rw [eZX _ (qKk (Set.mem_image_of_mem D.map apn)), heD x hx]
  · rintro y ⟨x, hx, rfl⟩
    change eD (eB x) ∈ O
    rcases hx with hx | hx
    · have qKl := cUu (Set.mem_image_of_mem eB hx)
      have aah9 : eB x ∈ B.map '' Metric.ball (0 : cZ) 2 :=
        (Set.image_mono (Metric.ball_subset_ball (hr1.trans (by norm_num)))) qKl
      rw [mB8 _ (qKj aah9)]
      exact hrO qKl
    · have gQr : x ∈ D.map '' Metric.ball (0 : cZ) 2 :=
        (Set.image_mono (Metric.closedBall_subset_ball (by norm_num))) hx
      rw [eZX _ (qKk gQr)]
      exact hsO (himD (Set.mem_image_of_mem eD hx))
  · intro x hx
    change eD (eB x) = x
    rw [eZX x (fun h => hx (Or.inl h)), mB8 x (fun h => hx (Or.inr h))]
end PoincareMT.M38
end
section
open Set Topology Filter
open scoped ContDiff
namespace PoincareMT.M38
noncomputable def cLg (c : ℝ) : ℝ → ℝ :=
  Function.invFun (bwD c)
theorem iKt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) : bwD c (cLg c t) = t :=
  Function.rightInverse_invFun (qHe hc hc1) t
theorem mzx {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) : cLg c (bwD c t) = t :=
  Function.leftInverse_invFun (eZz hc hc1).injective t
theorem aabL {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) : cLg c t = (dsN c hc hc1).symm t := by
  apply (eZz hc hc1).injective
  rw [iKt hc hc1]
  exact (dsN c hc hc1).apply_symm_apply t |>.symm
theorem z8y {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : 0 < t) : 0 < cLg c t := by
  rw [aabL hc hc1]
  simpa only [qHf hc hc1] using
    (dsN c hc hc1).symm.strictMono ht
theorem z8C {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : 3 / 2 ≤ t) : cLg c t = t := by
  calc
    cLg c t =
        cLg c (bwD c t) :=
      congrArg (cLg c) (j99 c t ht).symm
    _ = t := mzx hc hc1 t
theorem mzy :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => bwD p.1 p.2) :=
  (contDiff_fst.mul contDiff_snd).add
    ((contDiff_const.sub contDiff_fst).mul (mAL.comp contDiff_snd))
noncomputable def iK5 (p : (ℝ × ℝ) × ℝ) : ℝ :=
  bwD p.1.1 p.2 - p.1.2
theorem qHg : ContDiff ℝ ∞ iK5 :=
  (mzy.comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)
theorem aabM {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t s : ℝ) :
    ((fderiv ℝ iK5 ((c, t), s)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)).IsInvertible := by
  have hinr : HasFDerivAt (fun u : ℝ => ((c, t), u))
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) s :=
    (hasFDerivAt_const (c, t) s).prodMk (hasFDerivAt_id s)
  have kL := (qHg.differentiable (by simp) ((c, t), s)).hasFDerivAt
  have hscalar : HasDerivAt (fun u => bwD c u - t)
      (deriv (bwD c) s) s :=
    ((iK6 c).differentiable (by simp) s).hasDerivAt.sub_const t
  have heq := (kL.comp s hinr).unique
    (hscalar.hasFDerivAt_equiv (qHh hc hc1 s).ne')
  rw [heq]
  exact ContinuousLinearMap.isInvertible_equiv
theorem qFr {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => cLg p.1 p.2) (c, t) := by
  let s := cLg c t
  have hs : iK5 ((c, t), s) = 0 := by
    change bwD c (cLg c t) - t = 0
    rw [iKt hc hc1, sub_self]
  have hF : ContDiffAt ℝ ∞ iK5 ((c, t), s) :=
    qHg.contDiffAt
  have hi := aabM hc hc1 t s
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hF.implicitFunction hn hi
  have hψ : ContDiffAt ℝ ∞ ψ (c, t) := hF.contDiffAt_implicitFunction hn hi
  have heq : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, t),
      bwD p.1 (ψ p) = p.2 := by
    filter_upwards [hF.eventually_apply_implicitFunction hn hi] with p hp
    change bwD p.1 (ψ p) - p.2 = iK5 ((c, t), s) at hp
    rw [hs] at hp
    exact sub_eq_zero.mp hp
  have hcoef : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, t), 0 < p.1 ∧ p.1 < 1 :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨hc, hc1⟩
  apply hψ.congr_of_eventuallyEq
  filter_upwards [heq, hcoef] with p hp hc'
  apply (eZz hc'.1 hc'.2).injective
  rw [iKt hc'.1 hc'.2, hp]
theorem z7D :
    Qq ℝ ∞ (fun p : ℝ × ℝ => cLg p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro p hp
  exact (qFr hp.1.1 hp.1.2 p.2).contDiffWithinAt
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
variable {Q : Type*} [Qd Q]
  [Qr (Qe ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q]
theorem aadT (C : bMj Q)
    (a : vG) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (C.cover ∘ blF a) :=
  fun z => (efG a z).comp
    (𝓡 3) Q (C.aHq (blF a z))
theorem aadU (C : bMj Q)
    (a : vG) (z u v : Qe ℝ (Fin 3)) :
    (eBd a).inner z u v =
      (eBa C).inner ((C.cover ∘ blF a) z)
        (mfderiv (𝓡 3) (𝓡 3) (C.cover ∘ blF a) z u)
        (mfderiv (𝓡 3) (𝓡 3) (C.cover ∘ blF a) z v) := by
  let e := blF a
  have hc : mfderiv (𝓡 3) (𝓡 3) (C.cover ∘ e) z =
      (mfderiv (𝓡 3) (𝓡 3) C.cover (e z)).comp (mfderiv (𝓡 3) (𝓡 3) e z) :=
    mfderiv_comp z
      ((C.aHq.contMDiff (e z)).mdifferentiableAt (by simp))
      ((efG a).contMDiff z |>.mdifferentiableAt (by simp))
  change cwc.inner (e z)
    (mfderiv (𝓡 3) (𝓡 3) e z u) (mfderiv (𝓡 3) (𝓡 3) e z v) = _
  rw [qIl C]
  change _ = (eBa C).inner (C.cover (e z))
    (mfderiv (𝓡 3) (𝓡 3) (C.cover ∘ e) z u)
    (mfderiv (𝓡 3) (𝓡 3) (C.cover ∘ e) z v)
  rw [hc]
  rfl
theorem qG8
    (C : bMj Q) (D : aO (eBa C)) :
    aC7 (eBa C) D := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro y u v hu hv huv
  obtain ⟨x, rfl⟩ := C.surjective y
  let f := C.cover ∘ blF (-x)
  have hf := aadT C (-x)
  have hcenter : f 0 = C.cover x := by
    simp only [f, Function.comp_apply, qIm, neg_neg]
  have hi : ∀ᶠ z in 𝓝 (0 : Qe ℝ (Fin 3)),
      (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible := by
    apply Filter.Eventually.of_forall
    intro z
    change (hf.mfderivToContinuousLinearEquiv (by simp) z).toContinuousLinearMap.IsInvertible
    exact ContinuousLinearMap.isInvertible_equiv
  have hm : ∀ᶠ z in 𝓝 (0 : Qe ℝ (Fin 3)),
      ∀ b c : Qe ℝ (Fin 3),
        (eBd (-x)).inner z b c =
          (eBa C).inner (f z)
            (mfderiv (𝓡 3) (𝓡 3) f z b) (mfderiv (𝓡 3) (𝓡 3) f z c) :=
    Filter.Eventually.of_forall (aadU C (-x))
  have hc := qIn (-x) D (f := f) (hf.contMDiff 0) hi hm
  rw [hcenter] at hc
  exact hc u v hu hv huv
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem z8Q
    {A B : l5.{u}} [IsEmpty B.carrier]
    (C : a8b A B) (i : Fin C.a4D) :
    C.kind i ≠ .awG := by
  intro hi
  obtain ⟨x, _⟩ := C.c3e i hi
  exact isEmptyElim x
theorem z8R
    {A B : l5.{u}} (C : a8b A B)
    {U : Set B.carrier} (hU : IsConnected U) :
    ∃ i : Fin C.a4D, C.kind i = .awG ∧ U ⊆ C.bA8 i := by
  obtain ⟨x, hx⟩ := hU.nonempty
  have bci : x ∈ ⋃ i : {i // C.kind i = .awG}, C.bA8 i.1 := by
    rw [C.ede]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp bci
  refine ⟨i.1, i.2, ?_⟩
  obtain ⟨y, hy⟩ := C.c3e i.1 i.2
  rw [hy] at hi ⊢
  rw [connectedComponent_eq hi]
  exact hU.subset_connectedComponent hx
def z8S
    {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
    [IsEmpty (F.slice T).carrier]
    (C : a8b
      (F.slice (F.aPe T hT).kQ) (F.slice T)) :
    iGG F T hT where
  conclusion := C
  qnl := z8Q C
end PoincareMT.M38
end
section
open Set
universe u
namespace PoincareMT
namespace ahm
theorem qCN {A C : l5.{u}} (B : ahm A)
    (U V : Set C.carrier) (e : ak4 A C B.closedBallᶜ U)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hW : IsSimplyConnected (U ∩ V)) (x : A.carrier) :
    ∃ y : C.carrier,
      Nonempty (b66 (Qg C.carrier y)
        (Qg A.carrier x)) := by
  obtain ⟨a, ⟨ea⟩⟩ := B.z3S x
  let b := e.toHomeomorph a
  obtain ⟨r, hr⟩ := VanKampen.myo U V b hU hV hcover hW
  refine ⟨b.1, ⟨?_⟩⟩
  exact (b66.ofRetraction r
    (FundamentalGroup.map (VanKampen.inclusion U) b) hr).trans
      (b66.ofMulEquiv
        ((e.toHomeomorph.bjn a).symm.trans ea))
end ahm
namespace a66
variable {A B C : l5.{u}} (S : a66 A B C)
include S
theorem z3T (x : A.carrier) :
    ∃ y : C.carrier,
      Nonempty (b66 (Qg C.carrier y)
        (Qg A.carrier x)) := by
  apply S.aP1.qCN S.ayh
    (S.aGn ∪ S.dWW (-1) 1) S.bet
    S.bC6 (S.bAM.union S.bMk) S.qCO
  rw [S.z3U]
  exact S.qCP (-1) 0 (by norm_num) le_rfl (by norm_num)
theorem z3V (x : B.carrier) :
    ∃ y : C.carrier,
      Nonempty (b66 (Qg C.carrier y)
        (Qg B.carrier x)) := by
  apply S.aYi.qCN S.aGn
    (S.ayh ∪ S.dWW (-1) 1) S.bbe
    S.bAM (S.bC6.union S.bMk) S.z3W
  rw [S.z3X]
  exact S.qCP 0 1 (by norm_num) (by norm_num) le_rfl
end a66
end PoincareMT
end
section
open Set Metric
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M74
local notation "ICollar" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
def dHl (p : e8) : e8 := (p.1, -p.2)
theorem qEn : Function.Involutive dHl := by
  intro p
  simp [dHl]
theorem iKo (p : e8) (a : ℝ) :
    dHl p ∈ univ ×ˢ Ioo (-a) a ↔ p ∈ univ ×ˢ Ioo (-a) a := by
  simp only [mem_prod, mem_univ, true_and, mem_Ioo, dHl]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem j93 : ContMDiff ICollar ICollar ∞ dHl :=
  contMDiff_fst.prodMk contMDiff_snd.neg
structure efA (Y : l5.{u}) where
  first : Qc Y.carrier cZ
  second : Qc Y.carrier cZ
  j9Q : first.target = univ
  j9R : second.target = univ
  disjoint : Disjoint first.source second.source
  bWC : Qo (𝓡 3) (𝓡 3) ∞ first first.source
  caB : Qo (𝓡 3) (𝓡 3) ∞ second second.source
  j9G : ContMDiff (𝓡 3) (𝓡 3) ∞ first.symm
  j9I : ContMDiff (𝓡 3) (𝓡 3) ∞ second.symm
  width : ℝ
  anr : 0 < width
  b9 : Qc e8 Y.carrier
  eZv : b9.source = univ ×ˢ Ioo (-width) width
  j9H : Qo ICollar (𝓡 3) ∞ b9 b9.source
  j9F : Qo (𝓡 3) ICollar ∞ b9.symm b9.target
  j9S : ∀ q s, s ∈ Ioo (-width) 0 → b9 (q, s) ∈ first.source
  j9T : ∀ q s, s ∈ Ioo 0 width → b9 (q, s) ∈ second.source
  eAW : ∀ q s, s ∈ Ioo (-width) 0 → first (b9 (q, s)) = (-1 / s) • q.1
  efB : ∀ q s, s ∈ Ioo 0 width → second (b9 (q, s)) = (1 / s) • q.1
  b2I : ∀ q, b9 (q, 0) ∉ first.source ∪ second.source
  cover : first.source ∪ second.source ∪ b9 '' (univ ×ˢ ({0} : Set ℝ)) = univ
namespace efA
variable {Y : l5.{u}} (D : efA Y)
theorem j9E (q : aZ) : (q, 0) ∈ D.b9.source := by
  rw [D.eZv]
  exact ⟨mem_univ _, neg_neg_of_pos D.anr, D.anr⟩
theorem myD (x : Y.carrier) :
    x ∈ D.first.source ∨ x ∈ D.second.source ∨ ∃ q, D.b9 (q, 0) = x := by
  have hx : x ∈ D.first.source ∪ D.second.source ∪
      D.b9 '' (univ ×ˢ ({0} : Set ℝ)) := D.cover.symm ▸ mem_univ x
  rcases hx with (hx | hx) | ⟨⟨q, s⟩, hs, hq⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · have hs0 : s = 0 := hs.2
    subst s
    exact Or.inr (Or.inr ⟨q, hq⟩)
theorem iKm (z : cZ) : z ∈ D.first.target := by
  rw [D.j9Q]
  trivial
theorem eZx (z : cZ) : z ∈ D.second.target := by
  rw [D.j9R]
  trivial
theorem z5v : D.first.symm 0 ≠ D.second.symm 0 := by
  intro h
  have h₁ := D.first.map_target (D.iKm 0)
  have h₂ := D.second.map_target (D.eZx 0)
  rw [h] at h₁
  exact disjoint_left.mp D.disjoint h₁ h₂
noncomputable def mzk : Qc e8 Y.carrier where
  toFun p := D.b9 (dHl p)
  invFun x := dHl (D.b9.symm x)
  source := univ ×ˢ Ioo (-D.width) D.width
  target := D.b9.target
  map_source' p hp := D.b9.map_source (by
    rw [D.eZv]
    exact (iKo p D.width).mpr hp)
  map_target' x hx := by
    have h := D.b9.map_target hx
    rw [D.eZv] at h
    exact (iKo (D.b9.symm x) D.width).mpr h
  left_inv' p hp := by
    rw [D.b9.left_inv (by
      rw [D.eZv]
      exact (iKo p D.width).mpr hp)]
    exact qEn p
  right_inv' x hx := by
    rw [qEn]
    exact D.b9.right_inv hx
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := D.b9.open_target
  continuousOn_toFun := D.b9.continuousOn.comp
    j93.continuous.continuousOn (by
      intro p hp
      rw [D.eZv]
      exact (iKo p D.width).mpr hp)
  continuousOn_invFun :=
    j93.continuous.comp_continuousOn D.b9.continuousOn_symm
@[simp] theorem qEo (p : e8) :
    D.mzk p = D.b9 (dHl p) := rfl
private theorem z69 :
    D.mzk '' (univ ×ˢ ({0} : Set ℝ)) =
      D.b9 '' (univ ×ˢ ({0} : Set ℝ)) := by
  ext x
  constructor
  · rintro ⟨⟨q, s⟩, hs, hx⟩
    have hs0 : s = 0 := hs.2
    subst s
    exact ⟨(q, 0), ⟨mem_univ _, mem_singleton 0⟩,
      by simpa only [qEo, dHl, neg_zero] using hx⟩
  · rintro ⟨⟨q, s⟩, hs, hx⟩
    have hs0 : s = 0 := hs.2
    subst s
    exact ⟨(q, 0), ⟨mem_univ _, mem_singleton 0⟩,
      by simpa only [qEo, dHl, neg_zero] using hx⟩
noncomputable def swap : efA Y where
  first := D.second
  second := D.first
  j9Q := D.j9R
  j9R := D.j9Q
  disjoint := D.disjoint.symm
  bWC := D.caB
  caB := D.bWC
  j9G := D.j9I
  j9I := D.j9G
  width := D.width
  anr := D.anr
  b9 := D.mzk
  eZv := rfl
  j9H := D.j9H.comp j93.contMDiffOn (by
    intro p hp
    rw [D.eZv]
    exact (iKo p D.width).mpr hp)
  j9F :=
    j93.comp_contMDiffOn D.j9F
  j9S q s hs := D.j9T q (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  j9T q s hs := D.j9S q (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  eAW q s hs := by
    change D.second (D.b9 (q, -s)) = (-1 / s) • q.1
    rw [D.efB q (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    congr 1
    simp [div_eq_mul_inv]
  efB q s hs := by
    change D.first (D.b9 (q, -s)) = (1 / s) • q.1
    rw [D.eAW q (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    congr 1
    simp
  b2I q := by
    change D.b9 (q, -0) ∉ D.second.source ∪ D.first.source
    simpa only [neg_zero, union_comm] using D.b2I q
  cover := by
    rw [D.z69, union_comm D.second.source D.first.source, D.cover]
end efA
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.a66
variable {A B C P Q : l5.{u}} (S : a66 A B C)
  {U : Set A.carrier} {V : Set B.carrier}
noncomputable def mzf
    (EA : ak4 P A univ U) (hU : IsOpen U)
    (fO : S.aP1.map '' ball (0 : cZ) 2 ⊆ U) :
    ak4 P C
      (S.aP1.frV EA hU fO).closedBallᶜ (S.cUI U) := by
  let E := (EA.puncture S.aP1 hU fO).trans
    (S.bet.restrictSource (U' := U ∩ S.aP1.closedBallᶜ) inter_subset_right)
  have himage : S.bet.map '' (U ∩ S.aP1.closedBallᶜ) =
      S.cUI U := by
    rw [S.qDQ, inter_comm U]
  exact {
    E with
    aoi := E.aoi.trans himage
    axZ := by rw [← himage]; exact E.axZ
    z7 := by rw [← himage]; exact E.z7
    yF := by rw [← himage]; exact E.yF }
noncomputable def mzg
    (EB : ak4 Q B univ V) (hV : IsOpen V)
    (kJ : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) :
    ak4 Q C
      (S.aYi.frV EB hV kJ).closedBallᶜ (S.cUJ V) := by
  let E := (EB.puncture S.aYi hV kJ).trans
    (S.bbe.restrictSource (U' := V ∩ S.aYi.closedBallᶜ) inter_subset_right)
  have himage : S.bbe.map '' (V ∩ S.aYi.closedBallᶜ) =
      S.cUJ V := by
    rw [S.qDR, inter_comm V]
  exact {
    E with
    aoi := E.aoi.trans himage
    axZ := by rw [← himage]; exact E.axZ
    z7 := by rw [← himage]; exact E.z7
    yF := by rw [← himage]; exact E.yF }
theorem z62
    (EA : ak4 P A univ U) (hU : IsOpen U)
    (fO : S.aP1.map '' ball (0 : cZ) 2 ⊆ U) (x : P.carrier) :
    (S.mzf EA hU fO).map x = S.bet.map (EA.map x) := rfl
theorem z63
    (EB : ak4 Q B univ V) (hV : IsOpen V)
    (kJ : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) (x : Q.carrier) :
    (S.mzg EB hV kJ).map x = S.bbe.map (EB.map x) := rfl
def mza (hU : Qt U) (hV : Qt V)
    (fO : S.aP1.map '' ball (0 : cZ) 2 ⊆ U)
    (kJ : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) :
    TopologicalSpace.Opens C.carrier :=
  ⟨S.gPy U V,
    (S.j9M hU hV fO kJ).isOpen⟩
noncomputable def z6F
    (EA : ak4 P A univ U)
    (EB : ak4 Q B univ V)
    (hU : Qt U) (hV : Qt V)
    (fO : S.aP1.map '' ball (0 : cZ) 2 ⊆ U)
    (kJ : S.aYi.map '' ball (0 : cZ) 2 ⊆ V) :
    a66 P Q
      (C.opens (S.mza hU hV fO kJ)) := by
  classical
  let T := S.mza hU hV fO kJ
  have qEh : S.cUI U ⊆ T := fun _ hx => Or.inl (Or.inl hx)
  have qEi : S.cUJ V ⊆ T := fun _ hx => Or.inl (Or.inr hx)
  have f4I : MapsTo S.collar (univ ×ˢ Ioo (-1 : ℝ) 1) T := by
    intro x hx
    exact S.qDS fO kJ (mem_image_of_mem _ hx)
  have mzh (z : aZ) : S.collar (z, 0) ∈ T :=
    Or.inr (mem_image_of_mem _ ⟨mem_univ z, mem_singleton 0⟩)
  let z0 : aZ := Classical.choice
    (NormedSpace.sphere_nonempty (E := cZ).mpr zero_le_one).coe_sort
  let y0 : T := ⟨S.collar (z0, 0), mzh z0⟩
  let qEj := (S.mzf EA hU.isOpen fO).mze
    T qEh y0
  let qEk := (S.mzg EB hV.isOpen kJ).mze
    T qEi y0
  let mzi := S.aP1.frV EA hU.isOpen fO
  let mzj := S.aYi.frV EB hV.isOpen kJ
  refine {
    aP1 := mzi
    aYi := mzj
    ayh := Subtype.val ⁻¹' S.cUI U
    aGn := Subtype.val ⁻¹' S.cUJ V
    bC6 := (S.myV hU.isOpen).preimage continuous_subtype_val
    bAM := (S.myW hV.isOpen).preimage continuous_subtype_val
    bet := qEj
    bbe := qEk
    b2H := ?_
    bMX := S.bMX
    collar := T.liftMap y0 S.collar
    bYe := S.bYe ∘ Subtype.val
    b7j := T.j9z y0 S.b7j f4I
    b7k := ?_
    cC8 := ?_
    drP := ?_
    bMk := ?_
    cKM := ?_
    deS := ?_
    b2I := ?_
    cover := ?_ }
  · exact Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp S.b2H hx.1 hy.1)
  · apply S.b7k.comp contMDiff_subtype_val.contMDiffOn
    rintro _ ⟨x, hx, rfl⟩
    change (T.liftMap y0 S.collar x).val ∈ S.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1)
    rw [T.cDA y0 S.collar (f4I hx)]
    exact mem_image_of_mem _ hx
  · intro x hx
    change S.bYe (T.liftMap y0 S.collar x).val = x
    rw [T.cDA y0 S.collar (f4I hx)]
    exact S.cC8 hx
  · rintro _ ⟨x, hx, rfl⟩
    change T.liftMap y0 S.collar (S.bYe (T.liftMap y0 S.collar x).val) =
      T.liftMap y0 S.collar x
    rw [T.cDA y0 S.collar (f4I hx), S.cC8 hx]
  · change IsOpen (T.liftMap y0 S.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1) : Set T)
    rw [T.qDh y0 S.collar f4I]
    exact S.bMk.preimage continuous_subtype_val
  · intro z s hs
    apply Subtype.ext
    have hr : 1 - s ∈ Ioo (1 : ℝ) 2 := by
      constructor <;> linarith [hs.1, hs.2]
    have hx : (1 - s) • z.val ∈ ball (0 : cZ) 2 := by
      simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_trans zero_lt_one hr.1), mem_sphere_zero_iff_norm.mp z.property,
        mul_one] using hr.2
    change (T.liftMap y0 S.collar (z, s)).val =
      (qEj.map (mzi.map ((1 - s) • z.val))).val
    rw [T.cDA y0 S.collar
      (f4I ⟨mem_univ z, hs.1, lt_trans hs.2 zero_lt_one⟩)]
    rw [(S.mzf EA hU.isOpen fO).qEg
      T qEh y0 (mzi.dWX z hr)]
    rw [S.z62,
      S.aP1.qDT EA hU.isOpen fO hx]
    exact S.cKM z s hs
  · intro z s hs
    apply Subtype.ext
    have hr : 1 + s ∈ Ioo (1 : ℝ) 2 := by
      constructor <;> linarith [hs.1, hs.2]
    have hx : (1 + s) • (S.bMX z).val ∈ ball (0 : cZ) 2 := by
      simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (lt_trans zero_lt_one hr.1),
        mem_sphere_zero_iff_norm.mp (S.bMX z).property, mul_one] using hr.2
    change (T.liftMap y0 S.collar (z, s)).val =
      (qEk.map (mzj.map ((1 + s) • (S.bMX z).val))).val
    rw [T.cDA y0 S.collar
      (f4I ⟨mem_univ z, lt_trans (by norm_num : (-1 : ℝ) < 0) hs.1, hs.2⟩)]
    rw [(S.mzg EB hV.isOpen kJ).qEg
      T qEi y0 (mzj.dWX (S.bMX z) hr)]
    rw [S.z63,
      S.aYi.qDT EB hV.isOpen kJ hx]
    exact S.deS z s hs
  · apply Set.disjoint_left.mpr
    rintro _ ⟨⟨z, s⟩, hs, rfl⟩ hy
    have hs0 : s = 0 := hs.2
    subst s
    have aZ5 : (T.liftMap y0 S.collar (z, 0)).val ∈ S.ayh ∪ S.aGn :=
      hy.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    rw [T.cDA y0 S.collar (mzh z)] at aZ5
    exact Set.disjoint_left.mp S.b2I
      (mem_image_of_mem _ ⟨mem_univ z, mem_singleton 0⟩) aZ5
  · apply eq_univ_of_forall
    intro x
    have hx : x.val ∈ S.cUI U ∪ S.cUJ V ∪
        S.collar '' (univ ×ˢ ({0} : Set ℝ)) := x.property
    rcases hx with (hx | hx) | ⟨⟨z, s⟩, hs, heq⟩
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · have hs0 : s = 0 := hs.2
      subst s
      refine Or.inr ⟨(z, 0), ⟨mem_univ z, mem_singleton 0⟩, ?_⟩
      apply Subtype.ext
      exact (T.cDA y0 S.collar (mzh z)).trans heq
end PoincareMT.a66
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.a66
variable {A B C P : l5.{u}} (S : a66 A B C)
theorem z6G {W : Set A.carrier}
    (hW : Qt W)
    (hdisjoint : Disjoint W (S.aP1.map '' ball (0 : cZ) 2)) :
    Qt (S.cUI W) := by
  have lC : S.aP1.map '' ball (0 : cZ) 2 ⊆ Wᶜ := by
    intro x hx hxW
    exact Set.disjoint_left.mp hdisjoint hxW hx
  have h := (S.j9M hW.compl isClopen_univ
    lC (subset_univ _)).compl
  rw [S.myX] at h
  simpa only [compl_compl, compl_univ, cUJ, preimage_empty,
    inter_empty, union_empty] using h
theorem z6H {W : Set B.carrier}
    (hW : Qt W)
    (hdisjoint : Disjoint W (S.aYi.map '' ball (0 : cZ) 2)) :
    Qt (S.cUJ W) := by
  have lC : S.aYi.map '' ball (0 : cZ) 2 ⊆ Wᶜ := by
    intro x hx hxW
    exact Set.disjoint_left.mp hdisjoint hxW hx
  have h := (S.j9M isClopen_univ hW.compl
    (subset_univ _) lC).compl
  rw [S.myX] at h
  simpa only [compl_compl, compl_univ, cUI, preimage_empty,
    inter_empty, empty_union] using h
noncomputable def z6J {W : Set A.carrier}
    (E : ak4 P A univ W)
    (hdisjoint : Disjoint W (S.aP1.map '' ball (0 : cZ) 2)) :
    ak4 P C univ (S.cUI W) := by
  have dVJ : W ⊆ S.aP1.closedBallᶜ := by
    intro x hx apn
    exact Set.disjoint_left.mp hdisjoint hx
      (S.aP1.myY (Subset.rfl) apn)
  let F := E.trans (S.bet.restrictSource dVJ)
  have himage : S.bet.map '' W = S.cUI W := by
    rw [S.qDQ, inter_eq_right.mpr dVJ]
  exact {
    F with
    aoi := F.aoi.trans himage
    axZ := by rw [← himage]; exact F.axZ
    z7 := by rw [← himage]; exact F.z7
    yF := by rw [← himage]; exact F.yF }
noncomputable def z6L {W : Set B.carrier}
    (E : ak4 P B univ W)
    (hdisjoint : Disjoint W (S.aYi.map '' ball (0 : cZ) 2)) :
    ak4 P C univ (S.cUJ W) := by
  have dVJ : W ⊆ S.aYi.closedBallᶜ := by
    intro x hx apn
    exact Set.disjoint_left.mp hdisjoint hx
      (S.aYi.myY (Subset.rfl) apn)
  let F := E.trans (S.bbe.restrictSource dVJ)
  have himage : S.bbe.map '' W = S.cUJ W := by
    rw [S.qDR, inter_eq_right.mpr dVJ]
  exact {
    F with
    aoi := F.aoi.trans himage
    axZ := by rw [← himage]; exact F.axZ
    z7 := by rw [← himage]; exact F.z7
    yF := by rw [← himage]; exact F.yF }
end PoincareMT.a66
end
section
noncomputable section
open CategoryTheory Limits Set
open scoped Manifold ContDiff Topology ContinuousMap
universe u
namespace Poincare.Topology
private theorem zX4
    (X : TopCat.{u}) [SimplyConnectedSpace X] (x : X)
    (h2 : IsZero (ayQ X 2)) :
    Subsingleton (HomotopyGroup.Pi 2 X x) := by
  have nW (k : Nat) (hk : 1 <= k) (hk' : k <= 1) :
      Subsingleton (HomotopyGroup.Pi k X x) := by
    have hk1 : k = 1 := by omega
    subst k
    exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
  refine ⟨fun a b => ?_⟩
  apply edF X x 0 nW
  exact h2.eq_of_tgt _ _
private theorem qAM
    (X : TopCat.{u}) [Qs X] (x : X)
    (nW : forall k : Nat, 1 <= k -> k <= 2 ->
      Subsingleton (HomotopyGroup.Pi k X x))
    (e3 : ayQ X 3 ≃ₗ[Int] Int) :
    Nonempty (HomotopyGroup.Pi 3 X x ≃* Ql Int) := by
  let e := (frI (ayQ X 3)).trans e3.toAddEquiv
  exact zX5 X 2 x e
    ⟨edF X x 1 nW,
      fpd X x 2 nW⟩
private theorem zX6
    (s : PoincareMT.aBi) :
    Nonempty (HomotopyGroup.Pi 3 PoincareMT.aBi s ≃* Ql Int) := by
  let X := TopCat.of PoincareMT.aBi
  let : SimplyConnectedSpace X := eG2 (n := 3) (by decide)
  apply qAM X s
  · intro k hk hk'
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact fZx (N := Fin 1) (by simp) s
    · exact fZx (N := Fin 2) (by simp) s
  · exact zX7.toLinearEquiv.trans
      (ULift.moduleEquiv : ULift Int ≃ₗ[Int] Int)
private theorem zX8
    {M : Type u} [Qd M]
    [Qr (Qe Real (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] :
    ∃ C : _root_.Topology.CWComplex (univ : Set M),
      letI := C
      (_root_.Topology.RelCWComplex.skeletonLT (univ : Set M)
        ((3 : ℕ∞) + 1) : Set M) = univ := by
  classical
  obtain ⟨I, horder, hfinite, ⟨h⟩, hcard⟩ :=
    frJ (M := M)
  let := horder
  let := hfinite
  obtain ⟨C, hC⟩ := zX9 (aJm I)
    (eZj I)
  let := C
  obtain ⟨zYa, zYb⟩ := hC
  let := zYa
  obtain ⟨D, hD⟩ := zYc h
  let := D
  have hdim (n : Nat) (j : _root_.Topology.CWComplex.cell (univ : Set M) n) :
      n <= 3 := by
    let s := (zYb n).some ((hD.2 n).some j)
    have hs := hcard s.val.val s.val.property
    have hsize := s.property
    omega
  refine ⟨D, Set.eq_univ_of_forall fun x => ?_⟩
  have hx : x ∈ ⋃ (n : Nat) (j : _root_.Topology.CWComplex.cell (univ : Set M) n),
      _root_.Topology.RelCWComplex.openCell (C := (univ : Set M)) n j := by
    exact (_root_.Topology.CWComplex.iUnion_openCell_eq_complex
      (C := (univ : Set M))).symm ▸ mem_univ x
  obtain ⟨n, hx⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  exact _root_.Topology.RelCWComplex.skeletonLT_mono
    (by exact_mod_cast Nat.add_le_add_right (hdim n j) 1)
    (_root_.Topology.RelCWComplex.openCell_subset_skeletonLT
      (C := (univ : Set M)) n j hj)
theorem zYd
    {M : Type u} [Qd M]
    [Qr (Qe Real (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [SimplyConnectedSpace M]
    (h2 : IsZero (ayQ M 2)) :
    Nonempty (PoincareMT.gwZ (M := M)) := by
  classical
  let x0 : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨C, hdim⟩ := zX8 (M := M)
  let := C
  obtain ⟨e3⟩ := eya x0
  have eAO (x : M) : Subsingleton (HomotopyGroup.Pi 1 M x) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := M) (x := x)).injective.subsingleton
  have efp (x : M) : Subsingleton (HomotopyGroup.Pi 2 M x) :=
    zX4 (TopCat.of M) x h2
  have nW (x : M) (k : Nat) (hk : 1 <= k) (hk' : k <= 2) :
      Subsingleton (HomotopyGroup.Pi k M x) := by
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact eAO x
    · exact efp x
  let eM (x : M) : HomotopyGroup.Pi 3 M x ≃* Ql Int :=
    Classical.choice (qAM (TopCat.of M) x (nW x) e3)
  let e := Homeomorph.Set.univ M
  let : Qs (univ : Set M) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  have hC1 (x : (univ : Set M)) :
      Subsingleton (HomotopyGroup.Pi 1 (univ : Set M) x) := by
    let := eAO x.val
    exact (eyv 0 e x).injective.subsingleton
  have hC2 (x : (univ : Set M)) :
      Subsingleton (HomotopyGroup.Pi 2 (univ : Set M) x) := by
    let := efp x.val
    exact (eyv 1 e x).injective.subsingleton
  let eC (x : (univ : Set M)) :
      HomotopyGroup.Pi 3 (univ : Set M) x ≃* Ql Int :=
    (eyv 2 e x).trans (eM x.val)
  let eS (s : PoincareMT.aBi) :
      HomotopyGroup.Pi 3 PoincareMT.aBi s ≃* Ql Int :=
    Classical.choice (zX6 s)
  obtain ⟨hCS⟩ := zYe hdim hC1 hC2 eC eS
  exact ⟨{
    orientation := lCt
    zYf := C
    basepoint := x0
    zYg := inferInstance
    ff4 := efp x0
    dng := ⟨eM x0⟩
    icN := ⟨e.symm.toHomotopyEquiv.trans hCS⟩
  }⟩
end Poincare.Topology
end
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.aeO.aqm
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qr (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
theorem c0p (i : Bool × Bool) :
    frontier (B.face i).carrier = B.coordinates i ''
      frontier (convexHull ℝ (range (afS B.iO))) := by
  let C := B.coordinates i
  let A := convexHull ℝ (range (afS B.iO))
  have hA : Qf A := (finite_range (afS B.iO)).isCompact_convexHull ℝ
  have hsub : A ⊆ C.source := B.aVt i
  have himage : C '' A ⊆ C.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.map_source (hsub hz)
  have hcompact := hA.image_of_continuousOn (C.continuousOn.mono hsub)
  have h : C.IsImage A (C '' A) := by
    intro z hz
    constructor
    · rintro ⟨w, hw, heq⟩
      exact C.injOn (hsub hw) hz heq ▸ hw
    · exact mem_image_of_mem C
  rw [B.aCZ]
  simpa only [inter_eq_right.mpr (hA.isClosed.frontier_subset.trans hsub),
    inter_eq_right.mpr (hcompact.isClosed.frontier_subset.trans himage)] using
    h.frontier.image_eq.symm
theorem r3h (i : Bool × Bool) : p ∈ frontier (B.face i).carrier := by
  apply (B.face i).aPE 2
  rw [B.c8t]
  exact P.nxe i B.iO.le
end PoincareMT.Topology.Surface.aeO.aqm
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
namespace aeO.aqm
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qr (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {r : M → ℝ} {p : M} {P : aeO r p}
  {x : Bool × Bool → M} (B : aqm P x)
omit [T2Space M] in
theorem ho8 : p ∈ interior (⋃ i, (B.face i).carrier) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (B.nxt.mem_nhds B.nxu) B.nxv)
theorem r3f (i : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face i).boundary 2).map t ∈ interior (⋃ j, (B.face j).carrier) := by
  let j : Bool × Bool := (i.1, !i.2)
  have hij : i ≠ j := by
    intro h
    have h' := congrArg Prod.snd h
    simp [j] at h'
  have hinter : (B.face i).carrier ∩ (B.face j).carrier ⊆ frontier (B.face i).carrier := by
    rw [(B.intersections hij).1 rfl, ← B.c8t i]
    exact (B.face i).aPE 2
  have h := lcD
    (B.face i) (B.face j) (B.coordinates i) (B.coordinates j)
    (afS B.iO) (afS B.iO)
    (B.aVt i) (B.aVt j)
    (B.aCZ i) (B.aCZ j) (B.amf i) (B.amf j)
    hinter 2 2 (B.bH3 i 2) (B.hp7 rfl) ht
  exact interior_mono (union_subset (subset_iUnion _ i) (subset_iUnion _ j)) h
theorem r3e (i : Bool × Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((B.face i).boundary 1).map t ∈ interior (⋃ j, (B.face j).carrier) := by
  let j : Bool × Bool := (!i.1, i.2)
  have hij : i ≠ j := by
    intro h
    have h' := congrArg Prod.fst h
    simp [j] at h'
  have hinter : (B.face i).carrier ∩ (B.face j).carrier ⊆ frontier (B.face i).carrier := by
    rw [(B.intersections hij).2.1 rfl, ← B.dkX i]
    exact (B.face i).aPE 1
  have h := lcD
    (B.face i) (B.face j) (B.coordinates i) (B.coordinates j)
    (afS B.iO) (afS B.iO)
    (B.aVt i) (B.aVt j)
    (B.aCZ i) (B.aCZ j) (B.amf i) (B.amf j)
    hinter 1 1 (B.bH3 i 1) (B.hp9 rfl) ht
  exact interior_mono (union_subset (subset_iUnion _ i) (subset_iUnion _ j)) h
omit [T2Space M] in
private theorem adMG (i : Bool × Bool) :
    ((B.face i).boundary 1).map 1 = ((B.face i).boundary 0).map 1 := by
  rw [B.amf i 1, B.amf i 0]
  simp [adz, Fin.succAbove]
omit [T2Space M] in
private theorem adMH (i : Bool × Bool) :
    ((B.face i).boundary 2).map 1 = ((B.face i).boundary 0).map 0 := by
  rw [B.amf i 2, B.amf i 0]
  simp [adz, Fin.succAbove, Fin.lt_def]
theorem jlC :
    frontier (⋃ i, (B.face i).carrier) ⊆
      ⋃ i, ((B.face i).boundary 0).map '' Icc (0 : ℝ) 1 := by
  have hclosed : IsClosed (⋃ i, (B.face i).carrier) :=
    isClosed_iUnion_of_finite (fun i => (B.face i).aoL)
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hclosed.frontier_subset hq)
  have aCe : q ∈ frontier (B.face i).carrier := by
    refine ⟨subset_closure hi, ?_⟩
    intro h
    exact hq.2 (interior_mono (subset_iUnion (fun j => (B.face j).carrier) i) h)
  rw [(B.face i).bLg] at aCe
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp aCe
  fin_cases k
  · exact mem_iUnion.mpr ⟨i, t, ht, rfl⟩
  · by_cases hzero : t = 0
    · subst t
      have heq : ((B.face i).boundary 1).map 0 = p := by
        rw [B.dkV i 0 (by simp)]
        simpa [Prod.zero_eq_mk] using P.c8m i
      exact False.elim (hq.2 (heq.symm ▸ B.ho8))
    by_cases hone : t = 1
    · subst t
      exact mem_iUnion.mpr ⟨i, 1, by simp, (B.adMG i).symm⟩
    exact False.elim (hq.2 (B.r3e i
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩))
  · by_cases hzero : t = 0
    · subst t
      have heq : ((B.face i).boundary 2).map 0 = p := by
        rw [B.c8l i 0 (by simp)]
        simpa [Prod.zero_eq_mk] using P.c8m i
      exact False.elim (hq.2 (heq.symm ▸ B.ho8))
    by_cases hone : t = 1
    · subst t
      exact mem_iUnion.mpr ⟨i, 0, by simp, (B.adMH i).symm⟩
    exact False.elim (hq.2 (B.r3f i
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hzero), lt_of_le_of_ne ht.2 hone⟩))
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
open Set
open scoped ContDiff Topology Manifold
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qr (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adOz (e : D.ajr)
    (F : Qc (Qe ℝ (Fin 2)) M)
    (G : Qc ℝ ℝ) (h : ℝ → ℝ)
    {a b l r : ℝ} (hab : a ≤ b) (hla : l < a) (hbr : b < r)
    (ha : 0 < a) (hb : b < 1) (caK : G.source = Ioo l r)
    (hmono : StrictMonoOn G G.source)
    (dv5 : ∀ x ∈ G.target, m8.symm (x, h x) ∈ F.source)
    (r7 : ∀ t ∈ G.source, (D.edge e.1 e.2).map t =
      F (m8.symm (G t, h (G t)))) :
    ∃ W : Set M, IsOpen W ∧ (D.edge e.1 e.2).map '' Icc a b ⊆ W ∧
      W ⊆ F.target ∧ ∀ z ∈ W,
        z ∈ acU D.centers D.radius ↔
          (m8 (F.symm z)).2 = h (m8 (F.symm z)).1 := by
  classical
  let c := (max l 0 + a) / 2
  let d := (b + min r 1) / 2
  have hc : max l 0 < c ∧ c < a := by
    have h := max_lt hla ha
    dsimp [c]
    constructor <;> linarith
  have hd : b < d ∧ d < min r 1 := by
    have h := lt_min hbr hb
    dsimp [d]
    constructor <;> linarith
  have hcd : c < d := hc.2.trans_le hab |>.trans hd.1
  have hc0 : 0 < c := (le_max_right l 0).trans_lt hc.1
  have hd1 : d < 1 := hd.2.trans_le (min_le_right r 1)
  have hJ : Icc c d ⊆ G.source := by
    rw [caK]
    exact fun t ht => ⟨(le_max_left l 0).trans_lt (hc.1.trans_le ht.1),
      ht.2.trans_lt (hd.2.trans_le (min_le_left r 1))⟩
  have hI : Icc a b ⊆ Ioo c d := fun t ht =>
    ⟨hc.2.trans_le ht.1, ht.2.trans_lt hd.1⟩
  have aae (t : ℝ) (ht : t ∈ G.source) :
      m8 (F.symm ((D.edge e.1 e.2).map t)) = (G t, h (G t)) := by
    rw [r7 t ht, F.left_inv (dv5 _ (G.map_source ht)),
      m8.apply_symm_apply]
  let T : Set M :=
    (⋃ j : {j : D.ajr // j ≠ e}, (D.edge j.1.1 j.1.2).map '' Icc (0 : ℝ) 1) ∪
      (D.edge e.1 e.2).map '' (Icc 0 c ∪ Icc d 1)
  have hT : IsClosed T := (isClosed_iUnion_of_finite (fun j : {j : D.ajr // j ≠ e} =>
    (D.i8N j.1).isClosed)).union
      (((isCompact_Icc.union isCompact_Icc).image (D.c8n e).continuous).isClosed)
  let ghG : M → ℝ := fun z => (m8 (F.symm z)).1
  let V : Set M := F.target ∩ ghG ⁻¹' Ioo (G c) (G d)
  have hV : IsOpen V :=
    (m8.continuous.comp_continuousOn F.continuousOn_symm).fst.isOpen_inter_preimage
      F.open_target isOpen_Ioo
  let W := V \ T
  have hW : IsOpen W := hV.inter hT.isOpen_compl
  have kO (t : ℝ) (ht : t ∈ Icc a b) : (D.edge e.1 e.2).map t ∉ T := by
    have dNq := hI ht
    have biM : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
    rintro (abZ | htail)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp abZ
      have hdis := Poincare.Topology.nxI
        (D.bzX e.1 e.2) (fun z hz => (D.fbo e j (Ne.symm j.2) hz).1)
      exact disjoint_left.mp hdis ⟨t, biM, rfl⟩ hj
    · obtain ⟨s, hs, heq⟩ := htail
      have dh2 : s ∈ Icc (0 : ℝ) 1 := by
        rcases hs with hs | hs
        · exact ⟨hs.1, hs.2.trans (hcd.le.trans hd1.le)⟩
        · exact ⟨(hc0.le.trans hcd.le).trans hs.1, hs.2⟩
      have hst := D.bzX e.1 e.2 dh2 (Ioo_subset_Icc_self biM) heq
      subst s
      exact hs.elim (fun hs => (not_le_of_gt dNq.1) hs.2)
        (fun hs => (not_le_of_gt dNq.2) hs.1)
  refine ⟨W, hW, ?_, fun z hz => hz.1.1, ?_⟩
  · rintro z ⟨t, ht, rfl⟩
    have htG := hJ (Ioo_subset_Icc_self (hI ht))
    refine ⟨⟨?_, ?_⟩, kO t ht⟩
    · rw [r7 t htG]
      exact F.map_source (dv5 _ (G.map_source htG))
    · change G c < ghG ((D.edge e.1 e.2).map t) ∧
        ghG ((D.edge e.1 e.2).map t) < G d
      dsimp only [ghG]
      rw [aae t htG]
      exact ⟨hmono (hJ (left_mem_Icc.mpr hcd.le)) htG (hI ht).1,
        hmono htG (hJ (right_mem_Icc.mpr hcd.le)) (hI ht).2⟩
  · intro z hz
    constructor
    · intro hzK
      rw [← D.cGI] at hzK
      obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hzK
      have hje : j = e := by
        by_contra hj
        exact hz.2 (Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, t, ht, rfl⟩))
      subst j
      have dNq : t ∈ Ioo c d := by
        constructor
        · by_contra h
          exact hz.2 (Or.inr ⟨t, Or.inl ⟨ht.1, le_of_not_gt h⟩, rfl⟩)
        · by_contra h
          exact hz.2 (Or.inr ⟨t, Or.inr ⟨le_of_not_gt h, ht.2⟩, rfl⟩)
      rw [aae t (hJ (Ioo_subset_Icc_self dNq))]
    · intro ia7
      have himage : G '' Icc c d = Icc (G c) (G d) :=
        (G.continuousOn.mono hJ).image_Icc_of_monotoneOn hcd.le (hmono.monotoneOn.mono hJ)
      have hx : ghG z ∈ G '' Icc c d := by
        rw [himage]
        exact Ioo_subset_Icc_self hz.1.2
      obtain ⟨t, ht, heq⟩ := hx
      have hzt : z = (D.edge e.1 e.2).map t := by
        rw [r7 t (hJ ht), heq]
        have jU : (ghG z, h (ghG z)) = m8 (F.symm z) := by
          exact Prod.ext rfl ia7.symm
        rw [jU, m8.symm_apply_apply, F.right_inv hz.1.1]
      rw [hzt, ← D.cGI]
      exact mem_iUnion.mpr ⟨e, t, ⟨hc0.le.trans ht.1, ht.2.trans hd1.le⟩, rfl⟩
theorem adNU (e : D.ajr)
    (F : Qc (Qe ℝ (Fin 2)) M)
    (G : Qc ℝ ℝ) (h : ℝ → ℝ)
    {a b l r : ℝ} (hab : a ≤ b) (hla : l < a) (hbr : b < r)
    (ha : 0 < a) (hb : b < 1) (caK : G.source = Ioo l r)
    (hmono : StrictMonoOn G G.source) (hh : Qj h G.target)
    (dv5 : ∀ x ∈ G.target, m8.symm (x, h x) ∈ F.source)
    (r7 : ∀ t ∈ G.source, (D.edge e.1 e.2).map t =
      F (m8.symm (G t, h (G t)))) :
    ∃ (X : Set ℝ) (δ : ℝ), IsOpen X ∧ Icc (G a) (G b) ⊆ X ∧ X ⊆ G.target ∧
      0 < δ ∧ ∀ x ∈ X, ∀ z : ℝ, |z| < δ →
        m8.symm (x, h x + z) ∈ F.source ∧
        (F (m8.symm (x, h x + z)) ∈
          acU D.centers D.radius ↔ z = 0) := by
  obtain ⟨W, hW, afn, hWF, fq⟩ :=
    D.adOz e F G h hab hla hbr ha hb caK hmono dv5 r7
  have hI : Icc a b ⊆ G.source := by
    rw [caK]
    exact fun t ht => ⟨hla.trans_le ht.1, ht.2.trans_lt hbr⟩
  have himage : G '' Icc a b = Icc (G a) (G b) :=
    (G.continuousOn.mono hI).image_Icc_of_monotoneOn hab (hmono.monotoneOn.mono hI)
  let lift : ℝ × ℝ → Qe ℝ (Fin 2) :=
    fun q => m8.symm (q.1, h q.1 + q.2)
  let S := F.source ∩ F ⁻¹' W
  have hS : IsOpen S := F.continuousOn.isOpen_inter_preimage F.open_source hW
  have hlift : Qj lift {q | q.1 ∈ G.target} :=
    m8.symm.continuous.comp_continuousOn
      (continuousOn_fst.prodMk ((hh.comp continuousOn_fst (fun _ hq => hq)).add continuousOn_snd))
  let V : Set (ℝ × ℝ) := {q | q.1 ∈ G.target} ∩ lift ⁻¹' S
  have hV : IsOpen V := hlift.isOpen_inter_preimage
    (G.open_target.preimage continuous_fst) hS
  have mJ : Icc (G a) (G b) ×ˢ {(0 : ℝ)} ⊆ V := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    have hz0 : z = 0 := hz
    subst z
    rw [← himage] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have htG := G.map_source (hI ht)
    refine ⟨htG, ?_⟩
    change m8.symm (G t, h (G t) + 0) ∈ S
    simp only [add_zero]
    refine ⟨dv5 _ htG, ?_⟩
    change F (m8.symm (G t, h (G t))) ∈ W
    rw [← r7 t (hI ht)]
    exact afn ⟨t, ht, rfl⟩
  obtain ⟨U, Z, hU, hZ, hIU, h0Z, hUZ⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hV mJ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hZ.mem_nhds (h0Z (mem_singleton (0 : ℝ))))
  refine ⟨U ∩ G.target, δ, hU.inter G.open_target, ?_, inter_subset_right, hδ, ?_⟩
  · intro x hx
    refine ⟨hIU hx, ?_⟩
    rw [← himage] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact G.map_source (hI ht)
  · intro x hx z hz
    have hloc := hUZ (a := (x, z)) ⟨hx.1, hball (by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz)⟩
    have hs := hloc.2.1
    refine ⟨hs, ?_⟩
    rw [fq _ hloc.2.2, F.left_inv hs, m8.apply_symm_apply]
    simp
end afO
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface
namespace aeO
universe u
variable {M : Type u} [Qd M]
  [Qr (Qe ℝ (Fin 2)) M] {r : M → ℝ} {p : M}
theorem adOp (P : aeO r p)
    (horizontal : Bool) (sign : ℝ) (i : Bool × Bool)
    (hi : (if (if horizontal then i.1 else i.2) then (1 : ℝ) else -1) = sign)
    (t : ℝ) :
    P.aBb i (bNW horizontal 1 t) =
      P.bxL (bNW horizontal sign t + P.center) := by
  change P.bxL
    (aey P.center i (bNW horizontal 1 t)) = _
  congr 1
  rw [← hi]
  rcases i with ⟨i, j⟩
  cases horizontal <;> cases i <;> cases j <;>
    ext <;> simp [awP, bNW]
end aeO
namespace afO
universe u
variable {M : Type u} [Qd M] [T2Space M]
  [Qr (Qe ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adOq {p : M}
    (P : aeO D.radius p)
    (hlocal : ∀ q ∈ P.carrier,
      q ∈ acU D.centers D.radius ↔ q ∈ P.circles)
    (a : D.ajr) {t₀ d : ℝ} (hd : d ≠ 0)
    (hp : (D.edge a.1 a.2).map t₀ = p) :
    ∃ (horizontal : Bool) (sign δ : ℝ) (A : Qc ℝ ℝ),
      (sign = 1 ∨ sign = -1) ∧ 0 < δ ∧ δ ≤ P.width ∧ A 0 = 0 ∧
      Icc 0 δ ⊆ A.source ∧ StrictMonoOn A A.source ∧
      Qq ℝ ∞ A A.source ∧ Qq ℝ ∞ A.symm A.target ∧
      (∀ t, A.symm t = sign * cNs horizontal (D.d1s P a t₀ d t)) ∧
      (∀ u ∈ Icc 0 δ, 0 ≤ A u ∧ A u < 1) ∧
      (∀ u ∈ Ioc 0 δ, 0 < A u ∧ A '' Icc 0 u = Icc 0 (A u)) ∧
      (∀ i : Bool × Bool,
        (if (if horizontal then i.1 else i.2) then (1 : ℝ) else -1) = sign →
        (∀ u ∈ Icc 0 δ,
          (D.edge a.1 a.2).map (t₀ + d * A u) =
            P.aBb i (bNW horizontal 1 u)) ∧
        (∀ u ∈ Ioc 0 δ,
          (fun t => (D.edge a.1 a.2).map (t₀ + d * t)) '' Icc 0 (A u) =
            (fun v => P.aBb i (bNW horizontal 1 v)) '' Icc 0 u)) ∧
      (((t₀ = 0 ∧ d = 1) ∨ (t₀ = 1 ∧ d = -1)) →
        ∀ u ∈ Icc 0 δ, t₀ + d * A u ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨U, hU, hU0, hf, hf0, hreg, aQm⟩ :=
    D.adNN P hlocal a hd hp
  let η : ℝ → M := fun t => (D.edge a.1 a.2).map (t₀ + d * t)
  have hη : Continuous η := (D.c8n a).continuous.comp (by fun_prop)
  have hpC : p ∈ P.coordinates.target :=
    P.dys (P.dK7 P.eld)
  have hη0 : η 0 = p := by simpa [η] using hp
  let W := U ∩ (η ⁻¹' P.coordinates.target ∩ Ioo (-1 : ℝ) 1)
  have hW : IsOpen W := hU.inter ((P.coordinates.open_target.preimage hη).inter isOpen_Ioo)
  have hW0 : (0 : ℝ) ∈ W := ⟨hU0, by simpa only [mem_preimage, hη0] using hpC, by norm_num⟩
  have adOr : ∀ᶠ t in 𝓝 0,
      (D.d1s P a t₀ d t).1 = 0 ∨ (D.d1s P a t₀ d t).2 = 0 :=
    Filter.mem_of_superset (hU.mem_nhds hU0) aQm
  obtain ⟨k, sign, δ₀, A, hsign, hδ₀, hA0, hsource, htarget, hmono,
      hsmooth, d5t, yQ, mJ, a6E⟩ :=
    adD6 hW hW0 (hf.mono inter_subset_left)
      hf0 hreg adOr
  let δ := min δ₀ P.width
  have hδ : 0 < δ := lt_min hδ₀ P.anr
  have cX6 : δ ≤ δ₀ := min_le_left _ _
  have aUu : Icc 0 δ ⊆ A.source := (Icc_subset_Icc_right cX6).trans hsource
  have a5e : 0 ∈ A.source := hsource (left_mem_Icc.mpr hδ₀.le)
  have hbound (u : ℝ) (hu : u ∈ Icc 0 δ) : 0 ≤ A u ∧ A u < 1 := by
    have huA := aUu hu
    refine ⟨?_, (htarget (A.map_source huA)).2.2.2⟩
    simpa only [hA0] using hmono.monotoneOn a5e huA hu.1
  have awY (u : ℝ) (hu : u ∈ A.source) :
      η (A u) = P.bxL (bNW k sign u + P.center) := by
    have jU := mJ u hu
    change m8 (P.coordinates.symm (η (A u))) - P.center =
      bNW k sign u at jU
    have bVx := sub_eq_iff_eq_add.mp jU
    change η (A u) = P.coordinates (m8.symm
      (bNW k sign u + P.center))
    rw [← bVx, m8.symm_apply_apply,
      P.coordinates.right_inv (htarget (A.map_source hu)).2.1]
  refine ⟨k, sign, δ, A, hsign, hδ, min_le_right _ _, hA0, aUu,
    hmono, hsmooth, d5t, yQ, hbound, ?_, ?_, ?_⟩
  · intro u hu
    have h := a6E u ⟨hu.1, hu.2.trans cX6⟩
    exact ⟨h.1, h.2.1⟩
  · intro i hi
    have heq (u : ℝ) (hu : u ∈ Icc 0 δ) :
        η (A u) = P.aBb i (bNW k 1 u) := by
      rw [P.adOp k sign i hi]
      exact awY u (aUu hu)
    refine ⟨heq, ?_⟩
    intro u hu
    have himage := (a6E u ⟨hu.1, hu.2.trans cX6⟩).2.1
    rw [← himage, image_image]
    exact image_congr (fun v hv => heq v ⟨hv.1, hv.2.trans hu.2⟩)
  · intro j6 u hu
    have hb := hbound u hu
    rcases j6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa using ⟨hb.1, hb.2.le⟩
    · constructor <;> linarith [hb.1, hb.2]
end afO
end PoincareMT.Topology.Surface
end
