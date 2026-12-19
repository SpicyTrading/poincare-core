/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import PoincareCore.Part106
import PoincareCore.Part107
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => AddCircle
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => IsCompact
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => Diffeomorph
local notation:max "Qk" => LocallyPathConnectedSpace
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => DiscreteTopology
local notation:max "Qn" => IsManifold
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
namespace Geometry
variable {E X ι ν : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qe X] [T2Space X] [Fintype ν]
  {e : ι → Qa X (ν → ℝ)}
private theorem rub
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz (ν → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f₀ f₁ g : E → X} (h₀ : e5 e f₀ K.space)
    (h₁ : e5 e f₁ K.space) (hg : Ql g K.space)
    (ao3 : ∀ y ∈ K.space, g y = f₀ y ∨ g y = f₁ y)
    (x : K.space) (hx : g x = f₀ x) :
    ∃ (i : ι) (N : SimplicialComplex ℝ E) (V : Set K.space),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen V ∧ x ∈ V ∧
      (Subtype.val : K.space → E) '' V ⊆ N.space ∧
      MapsTo g N.space (e i).source ∧ fF ((e i) ∘ g) N.space := by
  classical
  obtain ⟨i, hxi⟩ := hcover (f₀ x)
  by_cases heq : f₀ x = f₁ x
  · let U : Set K.space := {y | f₀ y ∈ (e i).source ∧ f₁ y ∈ (e i).source}
    have hU : IsOpen U :=
      ((e i).open_source.preimage h₀.continuousOn.domRestrict).inter
        ((e i).open_source.preimage h₁.continuousOn.domRestrict)
    obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNU⟩ :=
      K.a7f hK x hU ⟨hxi, heq ▸ hxi⟩
    have h₀i (y : E) (hy : y ∈ N.space) : f₀ y ∈ (e i).source :=
      (hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1
    have h₁i (y : E) (hy : y ∈ N.space) : f₁ y ∈ (e i).source :=
      (hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
    have hgi : MapsTo g N.space (e i).source := by
      intro y hy
      exact (ao3 y (hNK hy)).elim (fun h => h ▸ h₀i y hy) (fun h => h ▸ h₁i y hy)
    have h₀PL := (h₀.restrict_finite N hN hNK).dIF
      lV N hN i h₀i
    have h₁PL := (h₁.restrict_finite N hN hNK).dIF
      lV N hN i h₁i
    refine ⟨i, N, V, hN, hNK, hV, hxV, hVN, hgi, ?_⟩
    exact h₀PL.kp8 h₁PL
      ((e i).continuousOn.comp (hg.mono hNK) hgi) (fun y hy =>
        (ao3 y (hNK hy)).imp (congrArg (e i)) (congrArg (e i)))
  · let U : Set K.space := {y | f₀ y ∈ (e i).source ∧ g y ≠ f₁ y}
    have hU : IsOpen U := ((e i).open_source.preimage h₀.continuousOn.domRestrict).inter
      (isClosed_eq hg.domRestrict h₁.continuousOn.domRestrict).isOpen_compl
    obtain ⟨N, V, hN, hNK, hV, hxV, hVN, hNU⟩ :=
      K.a7f hK x hU ⟨hxi, by simpa only [hx] using heq⟩
    have h₀i (y : E) (hy : y ∈ N.space) : f₀ y ∈ (e i).source :=
      (hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1
    have hagree : EqOn g f₀ N.space := by
      intro y hy
      exact (ao3 y (hNK hy)).resolve_right
        (hNU (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
    refine ⟨i, N, V, hN, hNK, hV, hxV, hVN,
      fun y hy => hagree hy ▸ h₀i y hy, ?_⟩
    exact ((h₀.restrict_finite N hN hNK).dIF
      lV N hN i h₀i).congr (fun y hy => congrArg (e i) (hagree hy).symm)
theorem e5.ejv
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz (ν → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f₀ f₁ g : E → X} (h₀ : e5 e f₀ K.space)
    (h₁ : e5 e f₁ K.space) (hg : Ql g K.space)
    (ao3 : ∀ y ∈ K.space, g y = f₀ y ∨ g y = f₁ y) :
    e5 e g K.space := by
  refine ⟨hg, ?_⟩
  intro x
  rcases ao3 x x.property with hx | hx
  · exact rub hcover lV K hK h₀ h₁ hg ao3 x hx
  · exact rub hcover lV K hK h₁ h₀ hg
      (fun y hy => (ao3 y hy).symm) x hx
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
local notation "E" => ((ℝ × ℝ) × ℝ)
theorem actt
    {D : Type*} [Qb D] [Qf ℝ D] [FiniteDimensional ℝ D]
    {S : Set D} {f : D → E} (hf : fF f S) (r : ℝ) :
    fF (fun p => bnL r ((f p).1, 0)) S := by
  let x := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  let y := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
  have hx := hf.postcomp x
  have hy := hf.postcomp y
  have hnx := hf.postcomp (-x)
  have hny := hf.postcomp (-y)
  have hn : fF (fun p => ‖(f p).1‖) S := by
    apply ((hx.max hnx).max (hy.max hny)).congr
    intro p _
    change max (max (f p).1.1 (-(f p).1.1))
      (max (f p).1.2 (-(f p).1.2)) = ‖(f p).1‖
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg]
  have hr := hf.postcomp (ContinuousAffineMap.const ℝ E r)
  apply (hr.sub hn).cdm.congr
  intro p _
  have hp : ‖((f p).1, (0 : ℝ))‖ = ‖(f p).1‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg (f p).1)]
  change max 0 (r - ‖(f p).1‖) = max 0 (r - ‖((f p).1, (0 : ℝ))‖)
  rw [hp]
theorem actu
    {D : Type*} [Qb D] [Qf ℝ D] [FiniteDimensional ℝ D]
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {f : D → E} (hf : fF f K.space) (r : ℝ) :
    ∃ J : SimplicialComplex ℝ D, J.faces.Finite ∧ J.aqi K ∧
      J.n9 f ∧
      J.n9 (fun p => bnL r ((f p).1, 0)) ∧
      ∀ c : ℝ, J.n9 ((d0I r c) ∘ f) := by
  obtain ⟨M, hM, hMs, hMf⟩ := hf.prod_mk (actt hf r)
  obtain ⟨J, hJ, hJK, hJM⟩ := K.dgp M hK hM hMs.symm
  have hpair := hJM.a50 hMf
  have hJf := hpair.postcomp (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  have hJm := hpair.postcomp (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  refine ⟨J, hJ, hJK, hJf, hJm, ?_⟩
  intro c s hs
  obtain ⟨A, hA⟩ := hJf s hs
  obtain ⟨B, hB⟩ := hJm s hs
  let fst := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp A
  let snd := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp A
  refine ⟨fst.prod (snd - c • B), ?_⟩
  intro p hp
  have hAp : f p = A p := hA hp
  have hBp : bnL r ((f p).1, 0) = B p := hB hp
  change ((f p).1, (f p).2 - c * bnL r ((f p).1, 0)) =
    ((A p).1, (A p).2 - c * B p)
  rw [hBp, hAp]
theorem actp
    {D : Type*} [Qb D] [Qf ℝ D] [FiniteDimensional ℝ D]
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {f : D → E} (hf : fF f K.space) (r : ℝ) :
    ∃ J : SimplicialComplex ℝ D, J.faces.Finite ∧ J.aqi K ∧
      ∀ (N : SimplicialComplex ℝ D), N.faces.Finite → N.aqi J →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∃ (c : ℝ) (H : E ≃ₜ E), c ∈ Ioo (0 : ℝ) epsilon ∧
        H.toOpenPartialHomeomorph ∈ jz E ∧
        (∀ p, H p = (p.1, p.2 + c * bnL r p)) ∧
        EqOn H id (Metric.closedBall (0 : E) r)ᶜ ∧
        (∀ p, (H p).1 = p.1) ∧ (∀ p, (H.symm p).1 = p.1) ∧
        N.n9 ((d0I r c) ∘ f) ∧
        Disjoint (H '' {p : E | p.2 = 0})
          (f '' N.vertices ∩ {p : E | ‖p.1‖ < r}) := by
  obtain ⟨J, hJ, hJK, _, _, hflat⟩ := actu K hK hf r
  refine ⟨J, hJ, hJK, ?_⟩
  intro N hN hNJ epsilon hepsilon
  let rho : D → ℝ := fun p => -bnL r ((f p).1, 0)
  have hV := (N.asy hN).subset
    (inter_subset_left : N.vertices ∩ {p | rho p ≠ 0} ⊆ N.vertices)
  obtain ⟨c, hc, kO⟩ := hV.actv
    (fun p => (f p).2) rho (fun p hp hpzero => (hp.2 hpzero).elim)
    (lt_min hepsilon zero_lt_one)
  have hc1 : |c| < 1 := by rw [abs_of_pos hc.1]; exact hc.2.trans_le (min_le_right _ _)
  obtain ⟨H, hPL, hval, hoff, hfst, hinv⟩ := rAl r c hc1
  refine ⟨c, H, ⟨hc.1, hc.2.trans_le (min_le_left _ _)⟩,
    hPL, hval, hoff, hfst, hinv, hNJ.a50 (hflat c), disjoint_left.mpr ?_⟩
  rintro p hp ⟨⟨v, hv, rfl⟩, hpr⟩
  have jD : rho v ≠ 0 := by
    change -bnL r ((f v).1, 0) ≠ 0
    apply neg_ne_zero.mpr (ne_of_gt ?_)
    have hnorm : ‖((f v).1, (0 : ℝ))‖ = ‖(f v).1‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg (f v).1)]
    unfold bnL
    rw [hnorm]
    exact lt_max_of_lt_right (sub_pos.mpr hpr)
  apply kO v ⟨hv, jD⟩
  rw [nfk hval] at hp
  change (f v).2 = c * bnL r ((f v).1, 0) at hp
  change (f v).2 + c * (-bnL r ((f v).1, 0)) = 0
  rw [hp]
  ring
end PoincareMT.aY.bh9
end
section
open Set Geometry
namespace Geometry
theorem e5.rzZ
    {E V W X ι : Type*} [Qb E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qb V] [Qf ℝ V]
    [FiniteDimensional ℝ V] [Qb W] [Qf ℝ W]
    [FiniteDimensional ℝ W] [Qe X]
    {e : ι → Qa X V}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (B : Qa X V)
    (hB : ∀ i, (e i).symm.trans B ∈ jz V)
    (H : Qa V W) (hH : k7 H H.source)
    (x : K.space) (hxB : g x ∈ B.source) (hxH : B (g x) ∈ H.source) :
    ∃ (N : SimplicialComplex ℝ E) (U : Set K.space),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen U ∧ x ∈ U ∧
      Subtype.val '' U ⊆ N.space ∧
      (∀ z ∈ N.space, g z ∈ B.source ∧ B (g z) ∈ H.source) ∧
      fF (H ∘ B ∘ g) N.space ∧
      ∃ J : N.space ≃ₜ (H ∘ B ∘ g) '' N.space,
        J.f8 ∧ J.symm.f8 ∧
        (∀ z : N.space, (J z : W) = H (B (g z))) ∧
        ∀ w : (H ∘ B ∘ g) '' N.space, H (B (g (J.symm w))) = (w : W) := by
  let O : Set K.space := (fun z => g z) ⁻¹' (B.source ∩ B ⁻¹' H.source)
  have hO : IsOpen O := (B.isOpen_inter_preimage H.open_source).preimage
    hg.continuousOn.domRestrict
  obtain ⟨N, U, hN, hNK, hU, hxU, hUN, hNO⟩ :=
    K.a7f hK x hO ⟨hxB, hxH⟩
  have lC (z : E) (hz : z ∈ N.space) :
      g z ∈ B.source ∧ B (g z) ∈ H.source := hNO
    (show (⟨z, hNK hz⟩ : K.space) ∈ (Subtype.val : K.space → E) ⁻¹' N.space from hz)
  have aae := (hg.restrict_finite N hN hNK).c4F
    N hN B hB (fun z hz => (lC z hz).1)
  have kL : fF (H ∘ B ∘ g) N.space :=
    hH.afH aae (fun z hz => (lC z hz).2)
  have hinj : InjOn (H ∘ B ∘ g) N.space := by
    intro u hu v hv heq
    exact hgi (hNK hu) (hNK hv) (B.injOn (lC u hu).1 (lC v hv).1
      (H.injOn (lC u hu).2 (lC v hv).2 heq))
  obtain ⟨J, hJ, aPL⟩ := kL.akI hinj
  refine ⟨N, U, hN, hNK, hU, hxU, hUN, lC, kL, J, hJ, hJ.symm, aPL, ?_⟩
  intro w
  exact (aPL (J.symm w)).symm.trans (congrArg Subtype.val (J.apply_symm_apply w))
end Geometry
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
theorem acl1
    {X : Type*} [Qe X] {R A C P : Set X}
    (hR : IsPreconnected R) (hA : IsClosed A) (hC : IsClosed C) (hP : IsClosed P)
    (hPC : P ⊆ C) (hopen : IsOpen ((Subtype.val : C → X) ⁻¹' P))
    (hne : P.Nonempty) (hcover : A ∪ C = R) (aph : A ∩ C ⊆ P) : C = P := by
  obtain ⟨U,hU,hPU⟩ := Set.b2Z hPC hopen
  have hdiff : C \ P = C \ U := by
    rw [hPU]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  have hclosed : IsClosed (C \ P) := hdiff ▸ hC.sdiff hU
  have hCR : C ⊆ R := fun _ hx => hcover.subset (Or.inr hx)
  have asK : R ⊆ (A ∪ P) ∪ (C \ P) := by
    intro x hx
    rcases hcover.symm.subset hx with ha|hc
    · exact Or.inl (Or.inl ha)
    · by_cases hp : x ∈ P
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨hc,hp⟩
  have hdis : Disjoint (A ∪ P) (C \ P) := by
    apply disjoint_left.mpr
    rintro x (ha|hp) ⟨hc,hnp⟩
    · exact hnp (aph ⟨ha,hc⟩)
    · exact hnp hp
  apply Subset.antisymm ?_ hPC
  intro x hx
  by_contra hxp
  obtain ⟨p,hp⟩ := hne
  obtain ⟨y,_,hy⟩ := isPreconnected_closed_iff.mp hR (A ∪ P) (C \ P)
    (hA.union hP) hclosed asK ⟨p,hCR (hPC hp),Or.inr hp⟩ ⟨x,hCR hx,hx,hxp⟩
  exact disjoint_left.mp hdis hy.1 hy.2
theorem acl0
    {X ι : Type*} [Qe X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R A C : Set X}
    (hR : IsPreconnected R) (hA : IsClosed A) (hC : Qg C) (he : j3 e C)
    {x : X} (hx : x ∈ C) (hcover : A ∪ C = R)
    (aph : A ∩ C ⊆ connectedComponentIn C x) :
    connectedComponentIn C x = C := by
  let : Qk C := he.locallyPathConnectedSpace
  exact (acl1 hR hA hC.isClosed
    (Set.bnk hC hx).isClosed
    (connectedComponentIn_subset C x) (Set.bNc hx)
    ⟨x,mem_connectedComponentIn hx⟩ hcover aph).symm
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
omit [FiniteDimensional ℝ E] in
theorem acnu
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (p : E) :
    IsOpen ((Subtype.val : K.space → E) ⁻¹'
      ((K.jZ p).space \ (K.link p).space)) := by
  classical
  let T := hK.toFinset.filter (fun s => p ∉ s)
  let D := ⋃ s ∈ T, convexHull ℝ (s : Set E)
  have hD : IsClosed D :=
    (T.finite_toSet.isCompact_biUnion (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have heq : (Subtype.val : K.space → E) ⁻¹'
      ((K.jZ p).space \ (K.link p).space) = Subtype.val ⁻¹' Dᶜ := by
    ext x
    constructor
    · intro hx hxD
      obtain ⟨s,hs,hxs⟩ := K.aYl hK x.property
      obtain ⟨u,hu,hxu⟩ := mem_space_iff.mp hx.1
      have hsu := K.aIr hs hu.1 hxs hxu
      have hps : p ∈ s := by
        by_contra hps
        apply hx.2
        exact (K.link p).convexHull_subset_space
          ⟨hs,hps,K.down_closed hu.2 (Finset.insert_subset_insert p hsu)
            (Finset.insert_nonempty p s)⟩ (intrinsicInterior_subset hxs)
      obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp hxD
      obtain ⟨hvK,hpv⟩ := Finset.mem_filter.mp hv
      exact hpv (K.aIr hs
        (hK.mem_toFinset.mp hvK) hxs hxv hps)
    · intro hx
      obtain ⟨s,hs,hxs⟩ := mem_space_iff.mp x.property
      have hps : p ∈ s := by
        by_contra hps
        exact hx (mem_iUnion₂.mpr ⟨s,Finset.mem_filter.mpr
          ⟨hK.mem_toFinset.mpr hs,hps⟩,hxs⟩)
      refine ⟨(K.jZ p).convexHull_subset_space
        ⟨hs,by simpa only [Finset.insert_eq_of_mem hps] using hs⟩ hxs,?_⟩
      intro ace
      obtain ⟨u,hu,hxu⟩ := mem_space_iff.mp ace
      exact hx (mem_iUnion₂.mpr ⟨u,Finset.mem_filter.mpr
        ⟨hK.mem_toFinset.mpr hu.1,hu.2.1⟩,hxu⟩)
  rw [heq]
  exact hD.isOpen_compl.preimage continuous_subtype_val
theorem acnv
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.space) :
    ∃ d q : Set E, c8 (Fin 2 → ℝ) d q ∧ d ⊆ K.space ∧
      p ∈ d \ q ∧ IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q)) := by
  classical
  obtain ⟨M,hM,hMK,hpM,b3d,cWH,i2r⟩ :=
    K.ryY hK hpure k9 abz hp
  obtain ⟨n,P,hPi,hP,ccS⟩ :=
    M.iRq hM b3d cWH p i2r
  have hd := (M.khO hM hpM P hP hPi ccS).blH
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have aJo : p ∈ (M.jZ p).space :=
    (M.jZ p).vertices_subset_space ⟨hpM,by
      simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)] using
        (show {p} ∈ M.faces from hpM)⟩
  have aSL : p ∉ (M.link p).space := by
    intro h
    obtain ⟨s,hs,hps⟩ := mem_space_iff.mp h
    exact hs.2.1 ((M.vertex_mem_convexHull_iff hpM hs.1).mp hps)
  refine ⟨(M.jZ p).space,(M.link p).space,hd,?_,⟨aJo,aSL⟩,?_⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := mem_space_iff.mp hx
    exact hMK.subset (M.convexHull_subset_space hs.1 hxs)
  · exact (M.acnu hM p).preimage
      (Homeomorph.setCongr hMK.symm).continuous
theorem acnw
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (oD : L.space = K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space) :
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 3 ∧ s ⊆ t) ∧
    (∀ s ∈ L.faces, s.card = 2 →
      {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
    (∀ p ∈ L.vertices, IsConnected (L.link p).space) := by
  classical
  have krR := K.acnx L hK hL oD hpure
  have eUP (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ 3 := by
    obtain ⟨t,_,ht,hst⟩ := krR s hs
    exact (Finset.card_le_card hst).trans_eq ht
  have hlocal (p : E) (hp : p ∈ L.space) :
      ∃ d q : Set E, c8 (Fin 2 → ℝ) d q ∧ d ⊆ L.space ∧
        p ∈ d \ q ∧ IsOpen ((Subtype.val : L.space → E) ⁻¹' (d \ q)) := by
    obtain ⟨d,q,hd,hdK,hpd,hopen⟩ := K.acnv
      hK hpure k9 abz (oD.subset hp)
    exact ⟨d,q,hd,hdK.trans oD.symm.subset,hpd,
      hopen.preimage (Homeomorph.setCongr oD).continuous⟩
  refine ⟨krR,?_,?_⟩
  · intro s hs hs2
    obtain ⟨p,hps⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
      (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hs)).convexHull
    obtain ⟨d,q,hd,hdL,hpd,hopen⟩ := hlocal p
      (L.convexHull_subset_space hs (intrinsicInterior_subset hps))
    exact L.gQ8 hL eUP hs hs2 hps hd hdL hpd hopen
  · intro p hp
    obtain ⟨d,q,hd,hdL,hpd,hopen⟩ := hlocal p (L.vertices_subset_space hp)
    exact L.qPR (by simp) hL hp hd hdL hpd hopen
theorem aqi.acni
    {K L : SimplicialComplex ℝ E} (hLK : L.aqi K)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space) :
    (∀ s ∈ L.faces, ∃ t ∈ L.faces, t.card = 3 ∧ s ⊆ t) ∧
    (∀ s ∈ L.faces, s.card = 2 →
      {t : Finset E | t ∈ L.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
    (∀ p ∈ L.vertices, IsConnected (L.link p).space) :=
  K.acnw L hK hL hLK.aaN hpure k9 abz
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.e5p
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem acmh
    {E F V : Type*}
    [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
    [Qb V] [Qf ℝ V] [FiniteDimensional ℝ V]
    {c q : Set E} (hc : c8 P2 c q)
    {a : E × ℝ → F} (ha : fF a (q ×ˢ I)) (hai : InjOn a (q ×ˢ I))
    {g : E → F} (hg : fF g c) (hgi : InjOn g c)
    (acR : ∀ z ∈ q, a (z,0) = g z)
    {B Top krI : Set F}
    (hB : c8 V B ((a '' (q ×ˢ I)) ∪ ((g '' c) ∪ Top)))
    (hTop : c8 P2 Top krI)
    (nd2 : krI = a '' (q ×ˢ {(1 : ℝ)}))
    (kS : Top ∩ (a '' (q ×ˢ I)) = krI)
    (nd3 : (g '' c) ∩ (a '' (q ×ˢ I)) = a '' (q ×ˢ {(0 : ℝ)}))
    (hdis : Disjoint Top (g '' c)) :
    ∃ H : (c ×ˢ I : Set (E × ℝ)) ≃ₜ B, H.f8 ∧
      (∀ z (hz : z ∈ c), (H ⟨(z,0),⟨hz,by norm_num⟩⟩ : F) = g z) ∧
      (∀ p (hp : p ∈ q ×ˢ I), (H ⟨p,⟨hc.1 hp.1,hp.2⟩⟩ : F) = a p) ∧
      (∀ p : (c ×ˢ I : Set (E × ℝ)), (H p : F) ∈ Top ↔ (p : E × ℝ).2 = 1) ∧
      (∀ p : (c ×ˢ I : Set (E × ℝ)), (H p : F) ∈ g '' c ↔ (p : E × ℝ).2 = 0) ∧
      ∀ p : (c ×ˢ I : Set (E × ℝ)), (H p : F) ∈ a '' (q ×ˢ I) ↔ (p : E × ℝ).1 ∈ q := by
  have c7a := hc.prod_singleton (0 : ℝ)
  have lo7 := hc.prod_singleton (1 : ℝ)
  have acmi := c7a
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := acmi
  let cxr : E × ℝ → F := fun p ↦ g p.1
  have cie : fF cxr (c ×ˢ {(0 : ℝ)}) :=
    hg.comp ⟨K,hK,hKs,K.wY (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap⟩
      (fun _ hp ↦ hp.1)
  have hbmi : InjOn cxr (c ×ˢ {(0 : ℝ)}) := by
    intro p hp s hs heq
    exact Prod.ext (hgi hp.1 hs.1 heq) (hp.2.trans hs.2.symm)
  have daC : cxr '' (c ×ˢ {(0 : ℝ)}) = g '' c := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨p.1,hp.1,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨(z,0),⟨hz,rfl⟩,rfl⟩
  have ryn := cie.akI hbmi
  rw [daC] at ryn
  obtain ⟨b,hb,atC⟩ := ryn
  obtain ⟨A,hA,a53⟩ := ha.akI hai
  have hprod := hc.prod (aa2 (show (0 : ℝ) < 1 from zero_lt_one))
  have hbd : (q ×ˢ I) ∪ (c ×ˢ ({0,1} : Set ℝ)) =
      (q ×ˢ I) ∪ ((c ×ˢ {(0 : ℝ)}) ∪ (c ×ˢ {(1 : ℝ)})) := by
    ext p
    simp only [mem_union,mem_prod,mem_insert_iff,mem_singleton_iff]
    tauto
  rw [hbd] at hprod
  have mN6 : (c ×ˢ {(1 : ℝ)}) ∩ (q ×ˢ I) = q ×ˢ {(1 : ℝ)} := by
    ext p
    constructor
    · exact fun h ↦ ⟨h.2.1,h.1.2⟩
    · intro h; exact ⟨⟨hc.1 h.1,h.2⟩,h.1,by rw [show p.2=1 from h.2]; norm_num⟩
  have acmk : Disjoint (c ×ˢ {(1 : ℝ)}) (c ×ˢ {(0 : ℝ)}) := by
    apply disjoint_left.mpr
    intro p hp hs
    have h1 : p.2=1 := hp.2
    have h0 : p.2=0 := hs.2
    linarith
  have adq (x : (c ×ˢ {(0 : ℝ)} : Set (E × ℝ))) :
      (x : E × ℝ) ∈ q ×ˢ I ↔ (b x : F) ∈ a '' (q ×ˢ I) := by
    rw [atC]
    constructor
    · intro hx
      refine ⟨(x.1.1,0),⟨hx.1,by norm_num⟩,?_⟩
      exact acR _ hx.1
    · intro hx
      have hm : cxr x ∈ (g '' c) ∩ (a '' (q ×ˢ I)) := ⟨⟨x.1.1,x.property.1,rfl⟩,hx⟩
      obtain ⟨p,hp,anH⟩ := nd3.subset hm
      have hg : g p.1 = g x.1.1 := (acR p.1 hp.1).symm.trans
        ((congrArg a (show (p.1,0)=p from Prod.ext rfl hp.2.symm)).trans anH)
      have heq := hgi (hc.1 hp.1) x.property.1 hg
      exact ⟨heq ▸ hp.1,by rw [show x.1.2=0 from x.property.2]; norm_num⟩
  have hagree (x : E × ℝ) (hx : x ∈ c ×ˢ {(0 : ℝ)}) (hy : x ∈ q ×ˢ I) :
      (b ⟨x,hx⟩ : F) = A ⟨x,hy⟩ := by
    rw [atC,a53]
    change g x.1 = a x
    rw [show x = (x.1,0) from Prod.ext rfl hx.2]
    exact (acR _ hy.1).symm
  have lW (x : (q ×ˢ I : Set (E × ℝ))) :
      (x : E × ℝ) ∈ q ×ˢ {(1 : ℝ)} ↔ (A x : F) ∈ krI := by
    rw [a53,nd2]
    constructor
    · exact fun hx ↦ ⟨x,hx,rfl⟩
    · rintro ⟨p,hp,hpv⟩
      have hpi : p ∈ q ×ˢ I := ⟨hp.1,by rw [show p.2=1 from hp.2]; norm_num⟩
      exact (hai hpi x.property hpv) ▸ hp
  obtain ⟨H,hH,hHb,hHA,htop,hbase,aT9⟩ := acml hprod hB
    lo7 hTop mN6 kS acmk hdis b hb A hA adq hagree lW
  refine ⟨H,hH,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (hHb ⟨(z,0),⟨hz,rfl⟩⟩).trans (atC _)
  · intro p hp
    exact (hHA ⟨p,hp⟩).trans (a53 _)
  · intro p
    simpa only [mem_prod,p.property.1,true_and,mem_singleton_iff] using (htop p).symm
  · intro p
    simpa only [mem_prod,p.property.1,true_and,mem_singleton_iff] using (hbase p).symm
  · intro p
    simpa only [mem_prod,p.property.2,and_true] using (aT9 p).symm
end PoincareMT.aY.dO.Annuli.e5p
end
section
open Set
namespace aH4
private theorem rwW {h : ℝ → ℝ}
    {eta delta r s t : ℝ} (hr : 0 ≤ r) (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (-delta) delta)
    (hbound : ∀ u ∈ Icc (-delta) delta, |h u| < eta)
    (hzero : ∀ u ∈ Icc (-delta) delta, h u = 0 ↔ u = 0)
    (aaj : ∀ u ∈ Icc (-delta) delta, 0 ≤ h u ↔ 0 ≤ u) :
    |h (move r s t) + s * displacement r t| < eta + r ∧
      (h (move r s t) + s * displacement r t = 0 ↔ t = 0) := by
  have hm := gYr hr hs ht
  constructor
  · calc
      |h (move r s t) + s * displacement r t| ≤
          |h (move r s t)| + |s * displacement r t| := abs_add_le _ _
      _ < eta + r := add_lt_add_of_lt_of_le (hbound _ hm)
        (rtR hr hs t)
  · constructor
    · intro heq
      apply (rtZ hr s t).mp
      by_cases ht0 : 0 ≤ t
      · obtain ⟨hm0, _, hw0, _⟩ := kqs hr hs ht0
        have hh0 : 0 ≤ h (move r s t) := (aaj _ hm).mpr hm0
        have hh : h (move r s t) = 0 := by linarith
        exact ⟨(hzero _ hm).mp hh, by linarith⟩
      · obtain ⟨hm0, _, _, hw0⟩ := kqt hr hs (le_of_not_ge ht0)
        have hh0 : h (move r s t) ≤ 0 := by
          by_contra hn
          have bxO : 0 < h (move r s t) := lt_of_not_ge hn
          have hmn : 0 ≤ move r s t := (aaj _ hm).mp bxO.le
          have hmzero : move r s t = 0 := le_antisymm hm0 hmn
          have czH := (hzero _ hm).mpr hmzero
          linarith
        have hh : h (move r s t) = 0 := by linarith
        exact ⟨(hzero _ hm).mp hh, by linarith⟩
    · intro ht0
      obtain ⟨hmzero, ara⟩ := (rtZ hr s t).mpr ht0
      rw [(hzero _ hm).mpr hmzero, ara, zero_add]
end aH4
namespace AddCircle
open Classical in
theorem acir {E : Type*} [Qe E]
    (p : ℝ) [Fact (0 < p)] {B : Set E} {a b eta delta r : ℝ}
    (jh : 0 < eta) (hdelta : 0 ≤ delta)
    (ha : 0 < a - 2 * eta) (hab : a + 2 * eta < b - 2 * eta)
    (hb : b + 2 * eta < p) (hr : 0 ≤ r) (boA : r < eta)
    {f : E × ℝ → AddCircle p} (hc : ContinuousOn f (B ×ˢ Icc (-delta) delta))
    (hf : MapsTo f (B ×ˢ Icc (-delta) delta)
      (bw6 p (a - eta) (a + eta) ∪
        bw6 p (b - eta) (b + eta)))
    (kH : ∀ z ∈ B ×ˢ Icc (-delta) delta,
      f z ∈ nV p a b ↔ 0 ≤ z.2)
    (cW : ∀ z ∈ B ×ˢ Icc (-delta) delta,
      f z ∈ ({(a : Qd p), (b : Qd p)} : Set (Qd p)) ↔ z.2 = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ B ×ˢ Icc (-delta) delta,
      (f (z.1, aH4.move r s z.2) +
          (((s * (if f (z.1, 0) = (a : Qd p) then 1 else -1) *
            aH4.displacement r z.2 : ℝ)) : Qd p) = (a : Qd p) ↔
        f z = (a : Qd p)) ∧
      (f (z.1, aH4.move r s z.2) +
          (((s * (if f (z.1, 0) = (a : Qd p) then 1 else -1) *
            aH4.displacement r z.2 : ℝ)) : Qd p) = (b : Qd p) ↔
        f z = (b : Qd p)) := by
  obtain ⟨v, _, hval, _, ae0, ajv⟩ :=
    rwX p jh hdelta ha hab hb hc hf kH cW
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
  have rwY : (a : Qd p) ≠ (b : Qd p) := by
    intro heq
    have acg8 := (coe_eq_coe_iff_of_mem_Ico haI hbI).mp heq
    linarith
  rintro s hs ⟨x, t⟩ ⟨hx, ht⟩
  have hm := aH4.gYr hr hs ht
  have hzt : (x, t) ∈ B ×ˢ Icc (-delta) delta := ⟨hx, ht⟩
  rcases ae0 x hx with zW | zW
  · have hlocal := (ajv x hx).1 zW
    have hbound (u : ℝ) (hu : u ∈ Icc (-delta) delta) : |v (x, u) - a| < eta :=
      (hlocal u hu).1
    have hzero (u : ℝ) (hu : u ∈ Icc (-delta) delta) : v (x, u) - a = 0 ↔ u = 0 :=
      sub_eq_zero.trans (hlocal u hu).2.1
    have aaj (u : ℝ) (hu : u ∈ Icc (-delta) delta) :
        0 ≤ v (x, u) - a ↔ 0 ≤ u :=
      sub_nonneg.trans (hlocal u hu).2.2.1
    obtain ⟨cQ, ndr⟩ :=
      aH4.rwW hr hs ht hbound hzero aaj
    let u := v (x, aH4.move r s t) + s * aH4.displacement r t
    have hdiff : u - a = (v (x, aH4.move r s t) - a) +
        s * aH4.displacement r t := by dsimp only [u]; ring
    have c8K : |u - a| < 2 * eta := by
      rw [hdiff]
      exact cQ.trans (by linarith)
    have ndt : u = a ↔ t = 0 := by
      calc
        u = a ↔ u - a = 0 := sub_eq_zero.symm
        _ ↔ (v (x, aH4.move r s t) - a) +
            s * aH4.displacement r t = 0 := by rw [hdiff]
        _ ↔ t = 0 := ndr
    have huI : u ∈ Ico (0 : ℝ) (0 + p) := by
      obtain ⟨hl, hu⟩ := abs_lt.mp c8K
      constructor <;> linarith
    have hub : u < b := by have := (abs_lt.mp c8K).2; linarith
    have ndu : (u : Qd p) = (a : Qd p) ↔ t = 0 :=
      (coe_eq_coe_iff_of_mem_Ico huI haI).trans ndt
    have ndv : (u : Qd p) ≠ (b : Qd p) :=
      fun heq => (ne_of_lt hub) ((coe_eq_coe_iff_of_mem_Ico huI hbI).mp heq)
    have ndw : f (x, t) = (a : Qd p) ↔ t = 0 := by
      constructor
      · intro heq
        exact (cW (x, t) hzt).mp (Or.inl heq)
      · intro ht0
        simpa only [ht0] using zW
    have ndx : f (x, t) ≠ (b : Qd p) := by
      intro heq
      have ht0 : t = 0 := (cW (x, t) hzt).mp (Or.inr heq)
      have bx7 : f (x, 0) = (b : Qd p) :=
        (congrArg (fun u : ℝ => f (x, u)) ht0).symm.trans heq
      exact rwY (zW.symm.trans bx7)
    have oA : f (x, aH4.move r s t) +
        (((s * (if f (x, 0) = (a : Qd p) then 1 else -1) *
          aH4.displacement r t : ℝ)) : Qd p) = (u : Qd p) := by
      rw [← hval (x, aH4.move r s t) ⟨hx, hm⟩, if_pos zW]
      simp only [mul_one, ← coe_add, u]
    rw [oA]
    exact ⟨ndu.trans ndw.symm, iff_of_false ndv ndx⟩
  · change f (x, 0) = (b : Qd p) at zW
    have hlocal := (ajv x hx).2 zW
    have hbound (u : ℝ) (hu : u ∈ Icc (-delta) delta) : |b - v (x, u)| < eta := by
      rw [abs_sub_comm]
      exact (hlocal u hu).1
    have hzero (u : ℝ) (hu : u ∈ Icc (-delta) delta) : b - v (x, u) = 0 ↔ u = 0 := by
      rw [sub_eq_zero, eq_comm]
      exact (hlocal u hu).2.1
    have aaj (u : ℝ) (hu : u ∈ Icc (-delta) delta) :
        0 ≤ b - v (x, u) ↔ 0 ≤ u :=
      sub_nonneg.trans (hlocal u hu).2.2.1
    obtain ⟨cQ, ndr⟩ :=
      aH4.rwW hr hs ht hbound hzero aaj
    let u := v (x, aH4.move r s t) - s * aH4.displacement r t
    have hdiff : b - u = (b - v (x, aH4.move r s t)) +
        s * aH4.displacement r t := by dsimp only [u]; ring
    have c8K : |u - b| < 2 * eta := by
      rw [abs_sub_comm, hdiff]
      exact cQ.trans (by linarith)
    have ndt : u = b ↔ t = 0 := by
      calc
        u = b ↔ b - u = 0 := by rw [sub_eq_zero, eq_comm]
        _ ↔ (b - v (x, aH4.move r s t)) +
            s * aH4.displacement r t = 0 := by rw [hdiff]
        _ ↔ t = 0 := ndr
    have huI : u ∈ Ico (0 : ℝ) (0 + p) := by
      obtain ⟨hl, hu⟩ := abs_lt.mp c8K
      constructor <;> linarith
    have hau : a < u := by have := (abs_lt.mp c8K).1; linarith
    have ndv : (u : Qd p) = (b : Qd p) ↔ t = 0 :=
      (coe_eq_coe_iff_of_mem_Ico huI hbI).trans ndt
    have ndu : (u : Qd p) ≠ (a : Qd p) :=
      fun heq => (ne_of_gt hau) ((coe_eq_coe_iff_of_mem_Ico huI haI).mp heq)
    have ndx : f (x, t) = (b : Qd p) ↔ t = 0 := by
      constructor
      · intro heq
        exact (cW (x, t) hzt).mp (Or.inr heq)
      · intro ht0
        simpa only [ht0] using zW
    have krb : f (x, 0) ≠ (a : Qd p) :=
      fun heq => rwY (heq.symm.trans zW)
    have ndw : f (x, t) ≠ (a : Qd p) := by
      intro heq
      have ht0 : t = 0 := (cW (x, t) hzt).mp (Or.inl heq)
      exact krb ((congrArg (fun u : ℝ => f (x, u)) ht0).symm.trans heq)
    have oA : f (x, aH4.move r s t) +
        (((s * (if f (x, 0) = (a : Qd p) then 1 else -1) *
          aH4.displacement r t : ℝ)) : Qd p) = (u : Qd p) := by
      rw [← hval (x, aH4.move r s t) ⟨hx, hm⟩, if_neg krb]
      have hmul : s * (-1) * aH4.displacement r t =
          -(s * aH4.displacement r t) := by ring
      simp only [hmul, ← coe_add, u, sub_eq_add_neg]
    rw [oA]
    exact ⟨iff_of_false ndu ndw, ndv.trans ndx.symm⟩
end AddCircle
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
theorem acgR
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ F)
    {p : E} (hps : p ∈ s) (f : E → F)
    (hf : (K.jZ p).n9 f)
    (hi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    (K.aaQ s).vertices.ncard = 2 := by
  classical
  let N := K.jZ p
  have hsN : s ∈ N.faces :=
    ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩
  let J := hf.afc hi
  have hJ : J.faces.Finite := hf.apx hi
    (hK.subset (fun _ ht => ht.1))
  have hsJ : s.image f ∈ J.faces :=
    (hf.aNm hi (N.subset_space hsN)).mpr hsN
  have dtr : (s.image f).card = Module.finrank ℝ F :=
    (Finset.card_image_iff.mpr (hi.mono (N.subset_space hsN))).trans hscard
  have cEc : f p ∈ interior J.space := by
    rw [hf.akX hi]
    exact hint
  have ace := J.coY hJ hsJ dtr
    ⟨f p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩), cEc⟩
  rw [hf.bYK hi hsN] at ace
  have hNl : N.aaQ s = K.aaQ s := by
    change (K.jZ p).aaQ s = K.aaQ s
    rw [← K.bUL]
    exact K.coZ (Finset.singleton_subset_iff.mpr hps)
  rwa [hNl] at ace
theorem iXm
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = Module.finrank ℝ F)
    {p : E} (hps : p ∈ s) (f : E → F)
    (hf : (K.jZ p).n9 f)
    (hi : InjOn f (K.jZ p).space)
    (hint : f p ∈ interior (f '' (K.jZ p).space)) :
    ∃ t ∈ K.faces, ∃ u ∈ K.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = Module.finrank ℝ F + 1 ∧
      u.card = Module.finrank ℝ F + 1 ∧ t ≠ u ∧
      ∀ v ∈ K.faces, s ⊆ v → v.card = Module.finrank ℝ F + 1 → v = t ∨ v = u := by
  have ace := K.acgR hK hs hscard hps f hf hi hint
  have hcount : {v | v ∈ K.faces ∧ v.card = Module.finrank ℝ F + 1 ∧ s ⊆ v}.ncard = 2 := by
    rw [K.a7d, hscard] at ace
    exact ace
  obtain ⟨t, u, htu, hset⟩ := ncard_eq_two.mp hcount
  have ht : t ∈ K.faces ∧ t.card = Module.finrank ℝ F + 1 ∧ s ⊆ t := by
    change t ∈ {v | v ∈ K.faces ∧ v.card = Module.finrank ℝ F + 1 ∧ s ⊆ v}
    rw [hset]
    exact Or.inl rfl
  have hu : u ∈ K.faces ∧ u.card = Module.finrank ℝ F + 1 ∧ s ⊆ u := by
    change u ∈ {v | v ∈ K.faces ∧ v.card = Module.finrank ℝ F + 1 ∧ s ⊆ v}
    rw [hset]
    exact Or.inr rfl
  refine ⟨t, ht.1, u, hu.1, ht.2.2, hu.2.2, ht.2.1, hu.2.1, htu, ?_⟩
  intro v hv hsv hvc
  have hmem : v ∈ {w | w ∈ K.faces ∧ w.card = Module.finrank ℝ F + 1 ∧ s ⊆ w} :=
    ⟨hv, hvc, hsv⟩
  rwa [hset] at hmem
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
theorem acdu
    {W : Set V} {a b : V} (hW : c8 ℝ W {a, b})
    (hab : a.1 < b.1) (ha : a.2 = 0) (hb : b.2 = 0)
    (hup : ∀ x ∈ W, 0 ≤ x.2) (mJ : W ∩ {x : V | x.2 = 0} = {a, b})
    (T : SimplicialComplex ℝ V) (hT : T.faces.Finite)
    (jG : ∀ x ∈ T.space, x.2 ≤ 0)
    (eEG : ∀ x ∈ T.space, x.2 = 0 → x = a ∨ x = b) :
    ∃ D : Set V, Qg D ∧ Convex ℝ D ∧ c8 V D (frontier D) ∧
      a ∈ frontier D ∧ b ∈ frontier D ∧ W ⊆ D ∧ segment ℝ a b ⊆ D ∧
      W \ {a, b} ⊆ interior D ∧ segment ℝ a b \ {a, b} ⊆ interior D ∧
      D ∩ {x : V | x.2 = 0} = segment ℝ a b ∧ D ∩ T.space ⊆ {a, b} := by
  classical
  obtain ⟨D₀, hcompact, hconvex, hD₀, ha₀, hb₀, qZz, qZA, cPv, cib, fuA⟩ :=
    qZp hW hab ha hb hup mJ
  obtain ⟨C₀, _, kO⟩ := acdv T hT hab ha hb jG eEG
  have acdw := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := acdw
  let L : ContinuousAffineMap ℝ V ℝ := ContinuousAffineMap.const ℝ V a.1 -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let R : ContinuousAffineMap ℝ V ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap -
    ContinuousAffineMap.const ℝ V b.1
  let Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hL : fF L W := hKs ▸ (K.wY L).afb hK
  have hR : fF R W := hKs ▸ (K.wY R).afb hK
  have hY : fF Y W := hKs ▸ (K.wY Y).afb hK
  have hzero (x : V) (hx : x ∈ W) (hy : Y x = 0) : L x ≤ 0 ∧ R x ≤ 0 := by
    have he : x = a ∨ x = b := by simpa using mJ.subset ⟨hx, hy⟩
    change a.1 - x.1 ≤ 0 ∧ x.1 - b.1 ≤ 0
    rcases he with he | he <;> rw [he] <;> constructor <;> linarith
  obtain ⟨CL, _, hCL⟩ := hL.gc9 hY hup (fun x hx hz => (hzero x hx hz).1)
  obtain ⟨CR, _, hCR⟩ := hR.gc9 hY hup (fun x hx hz => (hzero x hx hz).2)
  let C := max C₀ (max CL CR) + 1
  have hC₀ : C₀ ≤ C := by dsimp [C]; linarith [le_max_left C₀ (max CL CR)]
  have hCLt : CL < C := by dsimp [C]; linarith [le_max_right C₀ (max CL CR), le_max_left CL CR]
  have hCRt : CR < C := by dsimp [C]; linarith [le_max_right C₀ (max CL CR), le_max_right CL CR]
  let A : V →ᵃ[ℝ] ℝ := L.toAffineMap - C • Y.toAffineMap
  let B : V →ᵃ[ℝ] ℝ := R.toAffineMap - C • Y.toAffineMap
  let U : Set V := {x | A x ≤ 0 ∧ B x ≤ 0}
  let D := D₀ ∩ U
  have dVP : IsClosed U :=
    (isClosed_le A.continuous_of_finiteDimensional continuous_const).inter
      (isClosed_le B.continuous_of_finiteDimensional continuous_const)
  have ruU : Convex ℝ U := ((convex_Iic (0 : ℝ)).affine_preimage A).inter
    ((convex_Iic (0 : ℝ)).affine_preimage B)
  have hstrict {x : V} (hAx : A x < 0) (hBx : B x < 0) : x ∈ interior U := by
    exact mem_interior.mpr ⟨{y | A y < 0 ∧ B y < 0},
      (fun _ h => ⟨h.1.le, h.2.le⟩),
      ((isOpen_lt A.continuous_of_finiteDimensional continuous_const).inter
        (isOpen_lt B.continuous_of_finiteDimensional continuous_const)), ⟨hAx, hBx⟩⟩
  have hWU : W ⊆ U := by
    intro x hx
    have hl := hCL x hx
    have hr := hCR x hx
    have hy := hup x hx
    change a.1 - x.1 ≤ CL * x.2 at hl
    change x.1 - b.1 ≤ CR * x.2 at hr
    change a.1 - x.1 - C * x.2 ≤ 0 ∧ x.1 - b.1 - C * x.2 ≤ 0
    constructor <;> nlinarith
  have acdx : W \ {a, b} ⊆ interior U := by
    intro x hx
    have hy : 0 < x.2 := lt_of_le_of_ne (hup x hx.1) (by
      intro hz
      exact hx.2 (mJ.subset ⟨hx.1, hz.symm⟩))
    have hl := hCL x hx.1
    have hr := hCR x hx.1
    change a.1 - x.1 ≤ CL * x.2 at hl
    change x.1 - b.1 ≤ CR * x.2 at hr
    apply hstrict
    · change a.1 - x.1 - C * x.2 < 0
      nlinarith
    · change x.1 - b.1 - C * x.2 < 0
      nlinarith
  have hwU : segment ℝ a b ⊆ U := ruU.segment_subset
    (hWU (hW.1 (by simp))) (hWU (hW.1 (by simp)))
  have acdy : segment ℝ a b \ {a, b} ⊆ interior U := by
    intro x hx
    have acW := (bbn.ccR hab.ne).mp hx.1
    rw [uIcc_of_le hab.le] at acW
    have hy : x.2 = 0 := by simpa [bbn.height, ha, hb] using acW.2
    have hxa : a.1 < x.1 := lt_of_le_of_ne acW.1.1 (by
      intro he
      exact hx.2 (by left; exact Prod.ext he.symm (hy.trans ha.symm)))
    have hxb : x.1 < b.1 := lt_of_le_of_ne acW.1.2 (by
      intro he
      exact hx.2 (by right; exact Prod.ext he (hy.trans hb.symm)))
    apply hstrict
    · change a.1 - x.1 - C * x.2 < 0
      rw [hy, mul_zero]
      linarith
    · change x.1 - b.1 - C * x.2 < 0
      rw [hy, mul_zero]
      linarith
  have ruV : W \ {a, b} ⊆ interior D := by
    intro x hx
    change x ∈ interior (D₀ ∩ U)
    rw [interior_inter]
    exact ⟨cPv hx, acdx hx⟩
  have acdz : segment ℝ a b \ {a, b} ⊆ interior D := by
    intro x hx
    change x ∈ interior (D₀ ∩ U)
    rw [interior_inter]
    exact ⟨cib hx, acdy hx⟩
  have ehd := hD₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := ehd
  obtain ⟨M, hM, hMs⟩ := J.bKa hJ {A, B}
  have hMD : M.space = D := by simpa only [Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, hJs] using hMs
  have bhY : Qg D := hcompact.inter_right dVP
  have ruW : Convex ℝ D := hconvex.inter ruU
  have ee5 : c8 V D (frontier D) :=
    dtb bhY ruW
      (hW.sdiff_nonempty.mono ruV) M hM hMD
  have hWD : W ⊆ D := subset_inter qZz hWU
  have hwD : segment ℝ a b ⊆ D := subset_inter qZA hwU
  have cW {x : V} (hx : x ∈ frontier D₀) (hxD : x ∈ D) : x ∈ frontier D := by
    rw [frontier, bhY.isClosed.closure_eq]
    exact ⟨hxD, fun hi => hx.2 (interior_mono inter_subset_left hi)⟩
  refine ⟨D, bhY, ruW, ee5,
    cW ha₀ (hwD (left_mem_segment ℝ a b)),
    cW hb₀ (hwD (right_mem_segment ℝ a b)), hWD, hwD, ruV, acdz, ?_, ?_⟩
  · apply Subset.antisymm
    · exact fun x hx => fuA.subset ⟨hx.1.1, hx.2⟩
    · intro x hx
      exact ⟨hwD hx, (fuA.symm.subset hx).2⟩
  · intro x hx
    apply kO C hC₀ x hx.2
    have hh := hx.1.2
    change a.1 - x.1 - C * x.2 ≤ 0 ∧ x.1 - b.1 - C * x.2 ≤ 0 at hh
    constructor <;> linarith [hh.1, hh.2]
end PoincareMT.aY.dO
end
section
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.br8
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
def rvh (track : (ℝ × E) → E) (t : ℝ) (z : ℝ × E) : ℝ × E :=
  (z.1, track (min t (1 - z.1), z.2))
theorem acd6
    {A : Set E} (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A)) (t : I) :
    fF (rvh track t) (Icc (0 : ℝ) 1 ×ˢ A) := by
  obtain ⟨K, hK, hKs, q7⟩ := bnK
  have bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A) :=
    ⟨K, hK, hKs, q7⟩
  have hfst : fF (fun z : ℝ × E => z.1)
      (Icc (0 : ℝ) 1 ×ˢ A) :=
    ⟨K, hK, hKs, K.wY
      (ContinuousLinearMap.fst ℝ ℝ E).toContinuousAffineMap⟩
  have hsnd : fF (fun z : ℝ × E => z.2)
      (Icc (0 : ℝ) 1 ×ˢ A) :=
    ⟨K, hK, hKs, K.wY
      (ContinuousLinearMap.snd ℝ ℝ E).toContinuousAffineMap⟩
  have hconst (c : ℝ) : fF (fun _ : ℝ × E => c)
      (Icc (0 : ℝ) 1 ×ˢ A) :=
    ⟨K, hK, hKs, K.wY (ContinuousAffineMap.const ℝ (ℝ × E) c)⟩
  have apA : fF
      (fun z : ℝ × E => (min (t : ℝ) (1 - z.1), z.2)) (Icc (0 : ℝ) 1 ×ˢ A) :=
    ((hconst t).min ((hconst 1).sub hfst)).prod_mk hsnd
  have hmaps : MapsTo (fun z : ℝ × E => (min (t : ℝ) (1 - z.1), z.2))
      (Icc (0 : ℝ) 1 ×ˢ A) (Icc (0 : ℝ) 1 ×ˢ A) := by
    intro z hz
    exact ⟨⟨le_min t.property.1 (sub_nonneg.mpr hz.1.2),
      (min_le_left _ _).trans t.property.2⟩, hz.2⟩
  exact hfst.prod_mk (bnK.comp apA hmaps)
def rvi {A : Set E} (H : I → A ≃ₜ A)
    (hc : Continuous (fun z : I × A => H z.1 z.2))
    (hci : Continuous (fun z : I × A => (H z.1).symm z.2)) (t : I) :
    (Icc (0 : ℝ) 1 ×ˢ A) ≃ₜ (Icc (0 : ℝ) 1 ×ˢ A) :=
  (Homeomorph.Set.prod (Icc (0 : ℝ) 1) A).trans
    ((gYI H hc hci t).trans (Homeomorph.Set.prod (Icc (0 : ℝ) 1) A).symm)
theorem acd7
    {A : Set E} (H : I → A ≃ₜ A)
    (hc : Continuous (fun z : I × A => H z.1 z.2))
    (hci : Continuous (fun z : I × A => (H z.1).symm z.2))
    (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A))
    (hvalue : ∀ t : I, ∀ x : A, track ((t : ℝ), x) = (H t x : E)) (t : I) :
    (rvi H hc hci t).f8 := by
  refine ⟨rvh track t, acd6 track bnK t, ?_⟩
  intro x
  exact Prod.ext rfl (hvalue (cutoff t ⟨(x : ℝ × E).1, x.property.1⟩)
    ⟨(x : ℝ × E).2, x.property.2⟩).symm
end PoincareMT.aY.br8
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem ruT (G : E ≃ₜ E) {C : Set E}
    (hG : fF (G : E → E) C)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1})
    (hfix : ∀ i x, 1 ≤ L i x → G x = x)
    (J : SimplicialComplex ℝ (ℝ × E)) (hJ : J.faces.Finite)
    (htime : ∀ p ∈ J.space, p.1 ∈ Icc (0 : ℝ) 1) :
    fF (fun p : ℝ × E => G.buC p.1 p.2) J.space := by
  classical
  let A : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E 1).prod (ContinuousAffineMap.id ℝ E)
  let B : Set (ℝ × E) := A '' C
  let H : Set (ℝ × E) := convexJoin ℝ {0} B
  let T : ℝ × E → E := fun p => G.buC p.1 p.2
  have hG' := hG
  obtain ⟨K, hK, hKs, _⟩ := hG'
  have hA : fF A C := by
    rw [← hKs]
    exact (K.wY A).afb hK
  have r8 : fF (Prod.snd : ℝ × E → E) B :=
    hA.inverse (fun _ _ => rfl)
  have hbase : fF (fun p : ℝ × E => G p.2) B :=
    hG.comp r8 (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  have hB : B.Nonempty := by
    refine ⟨A 0, mem_image_of_mem A ?_⟩
    rw [hrep]
    simp
  let ht : ℝ × E →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ E
  have oW : ∀ p ∈ B, ht p = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rfl
  have hcone := hbase.dh9 hB ht oW
  have i1A : fF T H := hcone.congr (by
    intro p hp
    obtain ⟨y, hy, r, hr, rfl⟩ := (aTU B p).mp hp
    obtain ⟨x, hx, rfl⟩ := hy
    rw [ht.gdK _ (show ht (A x) = 1 from rfl)]
    change r • G x = G.buC (r * 1) (r • x)
    rw [mul_one]
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [G.gdL hr0, inv_smul_smul₀ hr0])
  have acdk := i1A
  obtain ⟨KH, hKH, hKHs, _⟩ := acdk
  obtain ⟨KI, hKI, aXA⟩ := J.a2f KH hJ hKH
  rw [hKHs] at aXA
  have lU : fF T (J.space ∩ H) := by
    rw [← aXA]
    exact i1A.restrict KI hKI (aXA.subset.trans inter_subset_right)
  have aqP (a : (ℝ × E) →ᵃ[ℝ] ℝ)
      (heq : ∀ p ∈ J.space, a p ≤ 0 → T p = p.2) :
      fF T (J.space ∩ {p | a p ≤ 0}) := by
    obtain ⟨KP, hKP, gQ5⟩ := J.bKa hJ {a}
    simp only [Finset.mem_singleton, forall_eq] at gQ5
    have hp := (KP.wY
      (ContinuousLinearMap.snd ℝ ℝ E).toContinuousAffineMap).afb hKP
    rw [gQ5] at hp
    exact hp.congr (fun p hp => (heq p hp.1 hp.2).symm)
  have hzero : fF T (J.space ∩ {p | p.1 ≤ 0}) :=
    aqP ht.toAffineMap (by
      intro p hp hz
      have ht0 : p.1 = 0 := (show p.1 ≤ 0 from hz).antisymm (htime p hp).1
      simp [T, ht0])
  have abY (i : ι) :
      fF T (J.space ∩ {p | p.1 ≤ L i p.2}) := by
    let a : (ℝ × E) →ᵃ[ℝ] ℝ :=
      ht.toAffineMap - ((L i).comp (LinearMap.snd ℝ ℝ E)).toAffineMap
    have heq (p : ℝ × E) (hp : p ∈ J.space) (ha : a p ≤ 0) : T p = p.2 := by
      have hi : p.1 ≤ L i p.2 := sub_nonpos.mp ha
      by_cases ht0 : p.1 = 0
      · simp [T, ht0]
      · have htpos : 0 < p.1 := lt_of_le_of_ne (htime p hp).1 (Ne.symm ht0)
        have abK : 1 ≤ L i (p.1⁻¹ • p.2) := by
          rw [map_smul, smul_eq_mul]
          exact (one_le_inv_mul₀ htpos).mpr hi
        dsimp only [T]
        rw [G.gdL ht0, hfix i _ abK,
          smul_inv_smul₀ ht0]
    simpa only [a, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      sub_nonpos, ht] using aqP a heq
  have hcover : ((J.space ∩ H) ∪ (J.space ∩ {p | p.1 ≤ 0})) ∪
      (⋃ i, J.space ∩ {p | p.1 ≤ L i p.2}) = J.space := by
    apply Subset.antisymm
    · rintro p ((hp | hp) | hp)
      · exact hp.1
      · exact hp.1
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact hi.1
    · intro p hp
      by_cases ht0 : p.1 ≤ 0
      · exact Or.inl (Or.inr ⟨hp, ht0⟩)
      have htpos : 0 < p.1 := lt_of_not_ge ht0
      by_cases hbound : ∀ i, L i p.2 ≤ p.1
      · apply Or.inl ∘ Or.inl
        refine ⟨hp, (aTU B p).mpr ?_⟩
        have hxC : p.1⁻¹ • p.2 ∈ C := by
          rw [hrep]
          intro i
          rw [map_smul, smul_eq_mul]
          exact (inv_mul_le_one₀ htpos).mpr (hbound i)
        refine ⟨A (p.1⁻¹ • p.2), mem_image_of_mem A hxC, p.1, htime p hp, ?_⟩
        exact Prod.ext (by simp [A]) (by simp [A, smul_inv_smul₀ htpos.ne'])
      · push Not at hbound
        obtain ⟨i, hi⟩ := hbound
        exact Or.inr (mem_iUnion.mpr ⟨i, hp, hi.le⟩)
  have ajC := bJZ
    (bJZ lU hzero) (fF.iUnion abY)
  rwa [hcover] at ajC
theorem f8.acdm
    {C : Set E} {e : C ≃ₜ C} (he : e.f8) (hC : IsClosed C)
    (hfix : ∀ x : C, (x : E) ∈ frontier C → e x = x)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (hrep : C = {x | ∀ i, L i x ≤ 1})
    (J : SimplicialComplex ℝ (ℝ × E)) (hJ : J.faces.Finite)
    (htime : ∀ p ∈ J.space, p.1 ∈ Icc (0 : ℝ) 1) :
    let G := e.aY7 hC hfix
    fF (fun p : ℝ × E => G.buC p.1 p.2) J.space ∧
    fF (fun p : ℝ × E => (G.buC p.1).symm p.2)
      J.space := by
  classical
  let G := e.aY7 hC hfix
  have hGC : fF (G : E → E) C := by
    obtain ⟨f, hf, hef⟩ := he
    exact hf.congr (fun x hx => (hef ⟨x, hx⟩).symm.trans
      (e.bBo hC hfix hx).symm)
  have hGiC : fF (G.symm : E → E) C := by
    obtain ⟨f, hf, hef⟩ := he.symm
    apply hf.congr
    intro x hx
    apply G.injective
    rw [G.apply_symm_apply, ← hef ⟨x, hx⟩]
    change e.aY7 hC hfix (e.symm ⟨x, hx⟩ : E) = x
    rw [e.bBo hC hfix (e.symm ⟨x, hx⟩).property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have atp (i : ι) (x : E) (hx : 1 ≤ L i x) : G x = x := by
    by_cases hxC : x ∈ C
    · have hbound : ∀ j, L j x ≤ 1 := by simpa only [hrep, mem_ofPred_eq] using hxC
      have ag8 : x ∈ frontier C := by
        rw [hrep, eEE L hL]
        exact ⟨hbound, i, (hbound i).antisymm hx⟩
      exact e.ga1 hC hfix ag8
    · exact e.b7E hC hfix hxC
  refine ⟨G.ruT hGC L hrep atp J hJ htime, ?_⟩
  have hi := G.symm.ruT hGiC L hrep
    (fun i x hx => G.injective (by rw [G.apply_symm_apply, atp i x hx])) J hJ htime
  simpa only [acdo] using hi
theorem f8.acdg
    {C : Set E} {e : C ≃ₜ C} (he : e.f8) (hC : IsClosed C)
    (hfix : ∀ x : C, (x : E) ∈ frontier C → e x = x)
    {ι : Type*} [Finite ι] (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    let G := e.aY7 hC hfix
    fF (fun p : ℝ × E => G.buC p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ C) ∧
    fF (fun p : ℝ × E => (G.buC p.1).symm p.2)
      (Icc (0 : ℝ) 1 ×ˢ C) := by
  classical
  let A : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {-AffineMap.id ℝ ℝ, AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1}
  have hA : Icc (0 : ℝ) 1 = {x | ∀ a ∈ A, a x ≤ 0} := by
    ext x
    simp [A]
  obtain ⟨KI, hKI, aXA⟩ := isCompact_Icc.b3f A hA
  have he' := he
  obtain ⟨f, ⟨K, hK, hKs, _⟩, _⟩ := he'
  obtain ⟨J, hJ, hJs, _⟩ := KI.bwJ K hKI hK
  rw [aXA, hKs] at hJs
  have h := he.acdm hC hfix L hL hrep J hJ
    (fun p hp => (hJs ▸ hp).1)
  rwa [hJs] at h
end Homeomorph
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.br8
variable {E F : Type*}
  [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
private theorem rvQ :
    fF (id : ℝ → ℝ) (Icc (0 : ℝ) 1) := by
  classical
  let A : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {-AffineMap.id ℝ ℝ, AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1}
  have hA : Icc (0 : ℝ) 1 = {x | ∀ a ∈ A, a x ≤ 0} := by
    ext x
    simp [A]
  obtain ⟨K, hK, hKs⟩ := isCompact_Icc.b3f A hA
  exact ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
theorem i1z {A : Set E} {C : Set F}
    (q : A ≃ₜ C) (hq : q.f8) (H : I → A ≃ₜ A)
    (track : (ℝ × E) → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A))
    (hvalue : ∀ t : I, ∀ x : A, track ((t : ℝ), x) = (H t x : E)) :
    ∃ g : (ℝ × F) → F,
      fF g (Icc (0 : ℝ) 1 ×ˢ C) ∧
      ∀ t : I, ∀ x : C, g ((t : ℝ), x) = (q (H t (q.symm x)) : F) := by
  obtain ⟨i, hi, hiv⟩ := hq.symm
  obtain ⟨f, hf, hfv⟩ := hq
  have him : MapsTo (Prod.map (id : ℝ → ℝ) i)
      (Icc (0 : ℝ) 1 ×ˢ C) (Icc (0 : ℝ) 1 ×ˢ A) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change i z.2 ∈ A
    rw [← hiv ⟨z.2, hz.2⟩]
    exact (q.symm ⟨z.2, hz.2⟩).property
  have htm : MapsTo track (Icc (0 : ℝ) 1 ×ˢ A) A := by
    intro z hz
    rw [hvalue ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩]
    exact (H ⟨z.1, hz.1⟩ ⟨z.2, hz.2⟩).property
  refine ⟨f ∘ track ∘ Prod.map id i,
    hf.comp (bnK.comp (rvQ.prodMap hi) him)
      (htm.comp him), ?_⟩
  intro t x
  change f (track ((t : ℝ), i x)) = _
  rw [← hiv x, hvalue, ← hfv]
theorem ncp
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : IsClosed C) {track g : (ℝ × E) → E}
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ C))
    (hg : Ql g (Icc (0 : ℝ) 1 ×ˢ K.space))
    (aEK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K.space ∩ C,
      g (t, x) = track (t, x))
    (cpx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K.space \ C, g (t, x) = x) :
    fF g (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  have hkid : fF (id : E → E) K.space :=
    (K.wY (ContinuousAffineMap.id ℝ E)).afb hK
  obtain ⟨J, hJ, hJs, _⟩ := rvQ.prodMap hkid
  have hsnd : fF (Prod.snd : ℝ × E → E) J.space :=
    (J.wY
      (ContinuousLinearMap.snd ℝ ℝ E).toContinuousAffineMap).afb hJ
  rw [← hJs]
  apply hsnd.rvn J hJ (isClosed_Icc.prod hC)
    bnK (hJs.symm ▸ hg)
  · intro z hz
    exact aEK z.1 (hJs ▸ hz.1).1 z.2 ⟨(hJs ▸ hz.1).2, hz.2.2⟩
  · intro z hz
    exact cpx z.1 (hJs ▸ hz.1).1 z.2
      ⟨(hJs ▸ hz.1).2, fun hx => hz.2 ⟨(hJs ▸ hz.1).1, hx⟩⟩
end PoincareMT.aY.br8
end
section
open Set Geometry Topology
namespace PoincareMT.aY
theorem j3.ab3t
    {E X ι : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ)} {R F : Set X}
    (he : j3 e R) (hR : IsCompact R) {x : X} (hx : x ∈ R)
    (hF : F ⊆ frontier R) {K : Set E} (hK : IsCompact K)
    (c : E × ℝ → X) {r : ℝ} (hr : 0 < r)
    (hi : IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = F)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r))) :
    let P := _root_.connectedComponentIn R x
    let K' := {z | z ∈ K ∧ c (z, 0) ∈ P}
    IsCompact P ∧ j3 e P ∧ IsCompact K' ∧
      IsClopen ((Subtype.val : K → E) ⁻¹' K') ∧
      IsEmbedding (fun z : (K' ×ˢ Icc (-r) r : Set (E × ℝ)) => c z) ∧
      IsOpen (c '' (K' ×ˢ Ioo (-r) r)) ∧
      c '' (K' ×ˢ ({0} : Set ℝ)) = F ∩ P ∧
      (∀ z ∈ K' ×ˢ Icc (-r) r, c z ∈ P ↔ 0 ≤ z.2) ∧
      (K'.Nonempty ↔ (F ∩ P).Nonempty) ∧
      (frontier P ⊆ F → c '' (K' ×ˢ ({0} : Set ℝ)) = frontier P) := by
  intro P K'
  let : LocallyPathConnectedSpace R := he.locallyPathConnectedSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hPc : IsCompact P := Set.bnk hR hx
  have hPo : IsOpen ((Subtype.val : R → X) ⁻¹' P) :=
    Set.bNc hx
  have hc : ContinuousOn c (K ×ˢ Icc (-r) r) :=
    continuousOn_iff_continuous_domRestrict.mpr hi.continuous
  have acbq (z : K) : c ((z : E), 0) ∈ R :=
    he.closed.frontier_subset (hF (hzero.subset ⟨(z, 0), ⟨z.2, rfl⟩, rfl⟩))
  have hc0 : Continuous (fun z : K => c ((z : E), 0)) :=
    hc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun z => ⟨z.2, neg_nonpos.mpr hr.le, hr.le⟩)
  let base : C(K, R) := ⟨fun z => ⟨c ((z : E), 0), acbq z⟩, hc0.subtype_mk _⟩
  let J : Set K := base ⁻¹' ((Subtype.val : R → X) ⁻¹' P)
  have hJ : IsClopen J :=
    ⟨hPc.isClosed.preimage hc0, hPo.preimage base.continuous⟩
  have gYz : J = (Subtype.val : K → E) ⁻¹' K' := by
    ext z
    exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩
  have nbU : (Subtype.val : K → E) '' J = K' := by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨w.2, hw⟩,
      fun hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩⟩
  have hKc : IsCompact K' := nbU ▸ hJ.isClosed.isCompact.image continuous_subtype_val
  have hsub : K' ⊆ K := fun _ hz => hz.1
  have hprod : K' ×ˢ Icc (-r) r ⊆ K ×ˢ Icc (-r) r := prod_mono hsub subset_rfl
  have hzero' : c '' (K' ×ˢ ({0} : Set ℝ)) = F ∩ P := by
    ext y
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨hzero.subset ⟨(z, 0), ⟨hz.1, rfl⟩, rfl⟩, hz.2⟩
    · rintro ⟨hyF, hyP⟩
      obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, hzy⟩ := hzero.symm.subset hyF
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(z, 0), ⟨⟨hz, hzy ▸ hyP⟩, rfl⟩, hzy⟩
  refine ⟨hPc, he.connectedComponentIn hR hx, hKc, gYz ▸ hJ,
    hi.comp (IsEmbedding.inclusion hprod), ?_, hzero', ?_, ?_, ?_⟩
  · let A : Set (E × ℝ) := K ×ˢ Icc (-r) r
    let first : C(A, K) := ⟨fun z => ⟨z.1.1, z.2.1⟩, by fun_prop⟩
    let time : C(A, ℝ) := ⟨fun z => z.1.2, by fun_prop⟩
    let V : Set A := first ⁻¹' J ∩ time ⁻¹' Ioo (-r) r
    have hV : IsOpen V := (hJ.isOpen.preimage first.continuous).inter
      (isOpen_Ioo.preimage time.continuous)
    let f : A → X := fun z => c z
    have hVW : f '' V ⊆ c '' (K ×ˢ Ioo (-r) r) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, ⟨z.2.1, hz.2⟩, rfl⟩
    have hWr : c '' (K ×ˢ Ioo (-r) r) ⊆ _root_.Set.range f := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩
    have himage : f '' V = c '' (K' ×ˢ Ioo (-r) r) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨⟨z.2.1, hz.1⟩, hz.2⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz.1.1, hz.2.1.le, hz.2.2.le⟩, ⟨hz.1.2, hz.2⟩, rfl⟩
    rw [← himage]
    exact hi.isInducing.df1 hV hopen hVW hWr
  · exact acbm c (hc.mono hprod)
      (fun z hz => kH z (hprod hz)) (fun z hz => hz.2)
  · constructor
    · rintro ⟨z, hz⟩
      exact ⟨c (z, 0), hzero'.subset ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz, _⟩ := hzero'.symm.subset hy
      exact ⟨z.1, hz.1⟩
  · intro cW
    obtain ⟨U, hU, hPU⟩ := Set.b2Z
      (connectedComponentIn_subset R x) hPo
    have hPF : frontier P = P ∩ frontier R :=
      Set.b20 he.closed hPc.isClosed hU hPU
    rw [hzero']
    apply subset_antisymm
    · intro y hy
      rw [hPF]
      exact ⟨hy.2, hF hy.1⟩
    · intro y hy
      exact ⟨cW hy, (hPF.subset hy).1⟩
end PoincareMT.aY
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*}
omit [FiniteDimensional ℝ E] in
theorem rus
    (R : SimplicialComplex ℝ E) (hR : R.faces.Finite)
    (C : ι → SimplicialComplex ℝ E) (hC : ∀ i, C i ≤ R)
    (S : Finset ι) (hne : S.Nonempty) :
    (S.inf' hne C).space = ⋂ i ∈ S, (C i).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    simp only [mem_iInter]
    intro i hi
    exact (C i).convexHull_subset_space (Finset.inf'_le C hi hs) hxs
  · intro hx
    have hall : ∀ i ∈ S, x ∈ (C i).space := by simpa using hx
    let i := hne.choose
    have hi : i ∈ S := hne.choose_spec
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hall i hi)
    have hxR : x ∈ R.space := R.convexHull_subset_space (hC i ht) hxt
    obtain ⟨s, hs, hxs⟩ := R.aYl hR hxR
    refine mem_space_iff.mpr ⟨s, ?_, intrinsicInterior_subset hxs⟩
    rw [ruq]
    exact mem_iInter₂.mpr (fun i hi =>
      R.bNj (C i) (hC i) hs hxs (hall i hi))
omit [FiniteDimensional ℝ E] in
theorem kmK
    (K : SimplicialComplex ℝ E) (he : K.space = ∅) : K.aiu = 0 := by
  have q7 : K.faces = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces hs
    have hx := K.convexHull_subset_space hs (subset_convexHull ℝ _ hp)
    rw [he] at hx
    exact hx
  have hcard (n : ℕ) : Nat.card (K.acf n) = 0 := by
    have hempty : IsEmpty (K.acf n) := ⟨fun s => by simpa [q7] using s.property.1⟩
    exact Nat.card_of_isEmpty
  simp only [aiu, hcard, Nat.cast_zero, sub_self, add_zero]
theorem kmH
    (K : SimplicialComplex ℝ E) (C : ι → SimplicialComplex ℝ E)
    (hCK : ∀ i, C i ≤ K) (S : Finset ι)
    (hcover : K.space = ⋃ i ∈ S, (C i).space) :
    K.faces = ⋃ i ∈ S, (C i).faces := by
  ext s
  constructor
  · intro hs
    have hne : (convexHull ℝ (s : Set E)).Nonempty := by
      obtain ⟨p, hp⟩ := K.nonempty_of_mem_faces hs
      exact ⟨p, subset_convexHull ℝ _ hp⟩
    obtain ⟨x, hx⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
    have hxK := K.convexHull_subset_space hs (intrinsicInterior_subset hx)
    rw [hcover] at hxK
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxK
    exact mem_iUnion₂.mpr ⟨i, hi,
      K.bNj (C i) (hCK i) hs hx hxi⟩
  · intro hs
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hs
    exact hCK i hi
theorem acbL
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (C D : ι → SimplicialComplex ℝ E)
    (hCK : ∀ i, C i ≤ K) (hDL : ∀ i, D i ≤ L)
    (hCD : ∀ i, (C i).space = (D i).space)
    (hc : ∀ i, Convex ℝ (C i).space)
    (P : ι → AffineSubspace ℝ E)
    (hCP : ∀ i, (C i).space ⊆ P i)
    (hdim : ∀ i, Module.finrank ℝ (P i).direction ≤ 2)
    (S : Finset ι)
    (fj3 : K.faces = ⋃ i ∈ S, (C i).faces)
    (acbU : L.faces = ⋃ i ∈ S, (D i).faces) :
    K.aiu = L.aiu := by
  classical
  let hCf := fun i => hK.subset (hCK i)
  let hDf := fun i => hL.subset (hDL i)
  rw [rur C hCf S K fj3,
    rur D hDf S L acbU]
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  let hT := (Finset.mem_filter.mp T.property).2
  let A := T.val.inf' hT C
  let B := T.val.inf' hT D
  have hA := K.rus hK C hCK T.val hT
  have hB := L.rus hL D hDL T.val hT
  have hAB : A.space = B.space := by rw [hA, hB]; simp only [hCD]
  obtain ⟨i, hi⟩ := hT
  have hAc : Convex ℝ A.space := by
    rw [hA]
    exact convex_iInter (fun i => convex_iInter (fun _ => hc i))
  have hAP : A.space ⊆ P i := by
    rw [hA]
    exact fun x hx => hCP i (mem_iInter₂.mp hx i hi)
  by_cases hne : A.space.Nonempty
  · have hAf : A.faces.Finite := (hCf i).subset (Finset.inf'_le C hi)
    have hBf : B.faces.Finite := (hDf i).subset (Finset.inf'_le D hi)
    rw [A.f7P hAf hAc hne (P i) hAP (hdim i),
      B.f7P hBf (hAB ▸ hAc)
        (hAB ▸ hne) (P i) (hAB ▸ hAP) (hdim i)]
  · have hAe := Set.not_nonempty_iff_eq_empty.mp hne
    rw [A.kmK hAe,
      B.kmK (hAB.symm.trans hAe)]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.Smoothing
variable {E : Type*} [Qb E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem abS9 (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E)) (hfinite : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hc : IsConnected (K.aaQ s).space)
    (hdim : ∀ t ∈ (K.aaQ s).faces, t.card ≤ 2)
    (abz : ∀ u : (K.aaQ s).vertices,
      (K.aaQ (s ∪ {u.val})).vertices.ncard = 2) :
    ContractibleSpace (c5T
      (2 + Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction)
      (K.ags s).space) := by
  let L := K.aaQ s
  have hL : L.faces.Finite := SimplicialComplex.cwM hfinite s
  let : Finite L.vertices := (L.asy hL).to_subtype
  have bsr : ∀ t ∈ L.lJ.faces, t.card ≤ 2 := by
    intro t ht
    simpa only [Finset.card_map] using hdim (t.map (Function.Embedding.subtype _)) ht
  have hdegree : ∀ u, (L.lJ.pZ.neighborSet u).ncard = 2 := by
    intro u
    rw [K.mNv s u]
    exact abz u
  obtain ⟨n, e, he⟩ := L.lJ.abTa bsr
    (L.bns hL hc) hdegree
  exact abTb K hK hs e (fun t => (he t).symm)
end PoincareMT.aY.Smoothing
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => (V2 × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
noncomputable def bVc : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] V :=
  ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousAffineEquiv
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.abFY
    (T : aqk R D b) (hb : b.f8)
    (p : T.disk.vertices) (c : E ≃ᴬ[ℝ] V) :
    ∃ (F : V2 → E) (K : SimplicialComplex ℝ V)
      (Q L : SimplicialComplex ℝ V2),
      (∀ x : Cube, F x = (b x : E)) ∧
      K.faces.Finite ∧ Convex ℝ K.space ∧ c p ∈ interior K.space ∧
      (∀ x ∈ K.space, c.symm x ∈ (T.aB3 p).chart.source) ∧
      K.n9 (fun x => bVc ((T.aB3 p).chart (c.symm x))) ∧
      InjOn (fun x => bVc ((T.aB3 p).chart (c.symm x))) K.space ∧
      Q.faces.Finite ∧ Convex ℝ Q.space ∧ T.inverse p ∈ interior Q.space ∧
      L.faces.Finite ∧ L.space = Q.space ∩ Cube ∧ Convex ℝ L.space ∧
      (interior L.space).Nonempty ∧
      (∀ x ∈ L.space, F x ∈ (T.aB3 p).chart.source) ∧
      L.n9 (fun x => (bVc ((T.aB3 p).chart (F x))).1) ∧
      InjOn (fun x => (bVc ((T.aB3 p).chart (F x))).1) L.space := by
  classical
  let H := (T.aB3 p).chart
  have hpK : (p : E) ∈ T.ambient.vertices := T.aQa p.property
  change {(p : E)} ∈ T.ambient.faces at hpK
  have aJo : {(p : E)} ∈ (T.ambient.jZ p).faces := by
    exact ⟨hpK, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
      using hpK⟩
  have hpH : (p : E) ∈ H.source := T.bKr p
    ((T.ambient.jZ p).subset_space aJo (by simp))
  have hpD : (p : E) ∈ D := T.beI.subset
    (T.disk.vertices_subset_space p.property)
  obtain ⟨F, hF, hbF⟩ := hb
  have hFb (x : Cube) : F x = (b x : E) := (hbF x).symm
  let z : Cube := b.symm ⟨p, hpD⟩
  have hz : T.inverse p = (z : V2) := T.inverse_eq ⟨p, hpD⟩
  have hFz : F z = p := (hFb z).trans
    (congrArg Subtype.val (b.apply_symm_apply ⟨p, hpD⟩))
  let U : Set V := c.symm ⁻¹' H.source
  have hU : IsOpen U := H.open_source.preimage c.symm.continuous
  have hpU : c p ∈ U := by
    change c.symm (c p) ∈ H.source
    rwa [c.symm_apply_apply]
  obtain ⟨K0, hK0, dXD, rms, cHg⟩ := hU.bYC hpU
  have hc : fF c.symm K0.space :=
    (K0.wY c.symm.toContinuousAffineMap).afb hK0
  have aEL : fF
      (fun x => bVc (H (c.symm x))) K0.space :=
    ((T.aB3 p).afd.afH hc cHg).postcomp
      bVc.toContinuousAffineMap
  obtain ⟨K, hK, asp, brP⟩ := aEL
  have hKi : InjOn (fun x => bVc (H (c.symm x))) K.space := by
    intro x hx y hy hxy
    exact c.symm.injective (H.injOn (cHg (asp.subset hx))
      (cHg (asp.subset hy)) (bVc.injective hxy))
  obtain ⟨W, hW, rmt⟩ := continuousOn_iff'.mp hF.continuousOn H.source H.open_source
  have hzW : (z : V2) ∈ W := (rmt.subset ⟨by
    change F z ∈ H.source
    rwa [hFz], z.property⟩).1
  obtain ⟨Q, hQ, bNr, hzQ, hQW⟩ := hW.bYC hzW
  have iQu := hF
  obtain ⟨J, hJ, a1w, _⟩ := iQu
  obtain ⟨L0, hL0, e0r⟩ := Q.a2f J hQ hJ
  have m6Y : L0.space = Q.space ∩ Cube := by rwa [a1w] at e0r
  have abQP : L0.space ⊆ Cube := m6Y.subset.trans inter_subset_right
  have iSa : fF F L0.space := hF.restrict L0 hL0 abQP
  have hmap : MapsTo F L0.space H.source := by
    intro x hx
    have hx' := m6Y.subset hx
    exact (rmt.symm.subset ⟨hQW hx'.1, hx'.2⟩).1
  let a : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] V2 :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.comp
      bVc.toContinuousAffineMap
  have azZ : fF
      (fun x => (bVc (H (F x))).1) L0.space :=
    ((T.aB3 p).afd.afH iSa hmap).postcomp a
  obtain ⟨L, hL, dFi, iUB⟩ := azZ
  have hLs : L.space = Q.space ∩ Cube := dFi.trans m6Y
  have iYt : Convex ℝ L.space := by
    rw [hLs]
    exact bNr.inter (convex_closedBall (0 : V2) 1)
  have abQQ : (interior Cube).Nonempty := by
    rw [interior_closedBall (0 : V2) one_ne_zero]
    exact ⟨0, mem_ball_self zero_lt_one⟩
  have bxJ : (z : V2) ∈ closure (interior Cube) := by
    rw [(convex_closedBall (0 : V2) 1).closure_interior_eq_closure_of_nonempty_interior
      abQQ, isClosed_closedBall.closure_eq]
    exact z.property
  obtain ⟨y, hyQ, mIJ⟩ := mem_closure_iff.mp bxJ (interior Q.space) isOpen_interior hzQ
  have fdv : (interior L.space).Nonempty := by
    rw [hLs, interior_inter]
    exact ⟨y, hyQ, mIJ⟩
  have f35 (x : V2) (hx : x ∈ L.space) : F x ∈ D := by
    rw [hFb ⟨x, (hLs.subset hx).2⟩]
    exact (b ⟨x, (hLs.subset hx).2⟩).property
  have hzero (x : V2) (hx : x ∈ L.space) : (H (F x)).2 = 0 := by
    have hxH := hmap (dFi.subset hx)
    rcases (T.aB3 p).model with ⟨_, adH⟩ | ⟨_, adH⟩
    · exact (adH (F x) hxH).mp (f35 x hx)
    · exact ((adH (F x) hxH).mp (f35 x hx)).2
  have hLi : InjOn (fun x => (bVc (H (F x))).1) L.space := by
    intro x hx y hy hxy
    have aae : bVc (H (F x)) = bVc (H (F y)) := by
      apply Prod.ext hxy
      change (H (F x)).2 = (H (F y)).2
      rw [hzero x hx, hzero y hy]
    have hFx : F x = F y := H.injOn (hmap (dFi.subset hx))
      (hmap (dFi.subset hy)) (bVc.injective aae)
    have eW9 : b ⟨x, (hLs.subset hx).2⟩ = b ⟨y, (hLs.subset hy).2⟩ := by
      apply Subtype.ext
      exact (hFb ⟨x, (hLs.subset hx).2⟩).symm.trans
        (hFx.trans (hFb ⟨y, (hLs.subset hy).2⟩))
    exact congrArg Subtype.val (b.injective eW9)
  refine ⟨F, K, Q, L, hFb, hK, ?_, ?_, ?_, brP, hKi,
    hQ, bNr, ?_, hL, hLs, iYt, fdv, ?_, iUB, hLi⟩
  · rwa [asp]
  · rwa [asp]
  · exact fun x hx => cHg (asp.subset hx)
  · rwa [hz]
  · exact fun x hx => hmap (dFi.subset hx)
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.riA
    (T : aqk R D b)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hscard : s.card = 2)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior R).Nonempty) :
    ∃ t ∈ T.disk.faces, ∃ u ∈ T.disk.faces,
      s ⊆ t ∧ s ⊆ u ∧ t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      ∀ v ∈ T.disk.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u := by
  classical
  obtain ⟨hi, oD⟩ := T.iYz
  let L := T.bzs.afc hi
  let q := s.image T.inverse
  have hL := T.bzs.apx hi (T.finite.subset T.aQa)
  have hq : q ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨s, hs, rfl⟩
  have hqc : q.card = Module.finrank ℝ V2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hscard] using
      Finset.card_image_iff.mpr (hi.mono (T.disk.subset_space hs))
  have abGL : (convexHull ℝ (q : Set V2) ∩ interior L.space).Nonempty := by
    obtain ⟨x, hxs, aga⟩ := nZ
    have hxD := T.beI.subset (T.disk.convexHull_subset_space hs hxs)
    let y := b.symm ⟨x, hxD⟩
    have hxy : T.inverse x = (y : V2) := T.inverse_eq ⟨x, hxD⟩
    refine ⟨T.inverse x, ?_, ?_⟩
    · rw [show (q : Set V2) = T.inverse '' (s : Set E) from Finset.coe_image,
        ← T.bzs.image_convexHull hs]
      exact mem_image_of_mem T.inverse hxs
    · have hyle : ‖(y : V2)‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using y.property
      have hyne : ‖(y : V2)‖ ≠ 1 := by
        intro he
        have hyS : (y : V2) ∈ sphere 0 1 := by
          simpa only [mem_sphere, dist_zero_right] using he
        have hxf := (kZ y).mpr hyS
        change (b (b.symm ⟨x, hxD⟩) : E) ∈ frontier R at hxf
        have hxf' : x ∈ frontier R := by simpa only [b.apply_symm_apply] using hxf
        exact hxf'.2 aga
      rw [oD, interior_closedBall', hxy, mem_ball_zero_iff]
      exact lt_of_le_of_ne hyle hyne
  obtain ⟨y, hyq, aB5⟩ :=
    (convex_convexHull ℝ (q : Set V2)).cwx
      isOpen_interior abGL
  obtain ⟨t, ht, u, hu, hqt, hqu, htc, huc, htu⟩ :=
    L.iYy hL hq hqc hyq aB5
  rw [T.bzs.aq0] at ht hu
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  obtain ⟨u₀, hu₀, rfl⟩ := hu
  have hsubset {v w : Finset E} (hv : v ∈ T.disk.faces) (hw : w ∈ T.disk.faces)
      (hvw : v.image T.inverse ⊆ w.image T.inverse) : v ⊆ w := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (hvw (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    exact hi (T.disk.subset_space hw hz) (T.disk.subset_space hv hx) hzx ▸ hz
  have hcard {v : Finset E} (hv : v ∈ T.disk.faces) :
      (v.image T.inverse).card = v.card := Finset.card_image_iff.mpr
        (hi.mono (T.disk.subset_space hv))
  have lGZ : t₀.card = 3 := by simpa only [hcard ht₀,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using htc
  have huc₀ : u₀.card = 3 := by simpa only [hcard hu₀,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using huc
  refine ⟨t₀, ht₀, u₀, hu₀, hsubset hs ht₀ hqt, hsubset hs hu₀ hqu,
    lGZ, huc₀, fun he => htu (congrArg (fun v => v.image T.inverse) he), ?_⟩
  intro v hv hsv hvc
  have hvL : v.image T.inverse ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨v, hv, rfl⟩
  have m4b : (v.image T.inverse).card = Module.finrank ℝ V2 + 1 := by
    simp only [hcard hv, hvc, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rcases L.m3T hqc
    (by rw [T.bzs.aq0]; exact ⟨t₀, ht₀, rfl⟩)
    (by rw [T.bzs.aq0]; exact ⟨u₀, hu₀, rfl⟩)
    hvL htc huc m4b hqt hqu (Finset.image_subset_image hsv) htu hyq with he | he
  · exact Or.inl (Finset.Subset.antisymm (hsubset hv ht₀ he.subset)
      (hsubset ht₀ hv he.symm.subset))
  · exact Or.inr (Finset.Subset.antisymm (hsubset hv hu₀ he.subset)
      (hsubset hu₀ hv he.symm.subset))
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.ei5
    (T : aqk R D b)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 3) :
    s ∉ T.boundary.faces := by
  classical
  intro hsF
  obtain ⟨hi, oD⟩ := T.iYz
  let L := T.bzs.afc hi
  let q := s.image T.inverse
  have hq : q ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨s, hs, rfl⟩
  have hqc : q.card = Module.finrank ℝ V2 + 1 := by
    simpa [hcard] using Finset.card_image_iff.mpr
      (hi.mono (T.disk.subset_space hs))
  have aCe : convexHull ℝ (q : Set V2) ⊆ frontier L.space := by
    intro y hy
    have eyl : y ∈ T.inverse '' convexHull ℝ (s : Set E) := by
      rw [T.bzs.image_convexHull hs]
      simpa only [q, Finset.coe_image] using hy
    obtain ⟨x, hx, rfl⟩ := eyl
    have hxD := T.beI.subset (T.disk.convexHull_subset_space hs hx)
    have hxF := T.bh4.subset (T.boundary.convexHull_subset_space hsF hx)
    have ciq : (b.symm ⟨x, hxD⟩ : V2) ∈ sphere 0 1 :=
      (kZ (b.symm ⟨x, hxD⟩)).mp (by simpa only [b.apply_symm_apply] using hxF)
    rw [oD, frontier_closedBall', T.inverse_eq ⟨x, hxD⟩]
    exact ciq
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior
    (convex_convexHull ℝ (q : Set V2))
    (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hq)).convexHull
  exact (aCe (intrinsicInterior_subset hy)).2
    (L.fwq hq hqc hy)
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "I" => Icc (0 : ℝ) (1 / 8)
private noncomputable def e4u (h t : ℝ) : ℝ := max t ((t + h) / 2)
private theorem abJz (h : ℝ) : StrictMono (e4u h) := by
  intro s t hst
  exact max_lt_max hst (by linarith)
private theorem abJA {h t : ℝ} (hh : h ∈ I) (ht : t ∈ I) :
    e4u h t ∈ I := by
  exact ⟨ht.1.trans (le_max_left _ _), max_le ht.2 (by linarith [hh.2, ht.2])⟩
private theorem abJB {h t : ℝ} (hh : h ∈ I) (ht : t ∈ I) :
    e4u h t = 0 ↔ t = 0 ∧ h = 0 := by
  constructor
  · intro he
    have ht0 : t ≤ 0 := he ▸ le_max_left t ((t + h) / 2)
    have hh0 : (t + h) / 2 ≤ 0 := he ▸ le_max_right t ((t + h) / 2)
    exact ⟨by linarith [ht.1], by linarith [ht.1, hh.1]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [e4u]
noncomputable def e4v {E : Type*} (h : E → ℝ)
    (p : E × ℝ) : E × ℝ := (p.1, e4u (h p.1) p.2)
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E] {S : Set E}
theorem abJC (h : E → ℝ)
    (hPL : fF h S) (hbound : MapsTo h S I) :
    fF (e4v h) (S ×ˢ I) ∧
      Function.Injective (e4v h) ∧
      MapsTo (e4v h) (S ×ˢ I) (S ×ˢ I) ∧
      (∀ p ∈ S ×ˢ I, (e4v h p).2 = 0 ↔ p.2 = 0 ∧ h p.1 = 0) ∧
      (∀ p ∈ S ×ˢ I, p.2 = 1 / 8 → e4v h p = p) ∧
      ∀ p ∈ S ×ˢ I, h p.1 = 0 → e4v h p = p := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 / 8 by norm_num)
  have m4x : fF (id : ℝ → ℝ) I :=
    hJI ▸ (J.wY (ContinuousAffineMap.id ℝ ℝ)).afb hJ
  have hprod := hPL.prodMap m4x
  obtain ⟨K, hK, hKS, _⟩ := hprod
  have hfst : fF (Prod.fst : E × ℝ → E) (S ×ˢ I) :=
    hKS ▸ (K.wY
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap).afb hK
  have ht : fF (Prod.snd : E × ℝ → ℝ) (S ×ˢ I) :=
    hKS ▸ (K.wY
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap).afb hK
  have hh : fF (fun p : E × ℝ => h p.1) (S ×ˢ I) :=
    hPL.comp hfst (fun _ hp => hp.1)
  have havg : fF (fun p : E × ℝ => (p.2 + h p.1) / 2) (S ×ˢ I) := by
    convert (ht.add hh).postcomp
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap using 1
    ext p
    change (p.2 + h p.1) / 2 = (1 / 2 : ℝ) * (p.2 + h p.1)
    ring
  refine ⟨hfst.prod_mk (ht.max havg), ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    change (p.1, e4u (h p.1) p.2) = (q.1, e4u (h q.1) q.2) at hpq
    have fO := congrArg (fun v : E × ℝ => v.1) hpq
    change p.1 = q.1 at fO
    have kJ := congrArg (fun v : E × ℝ => v.2) hpq
    change e4u (h p.1) p.2 = e4u (h q.1) q.2 at kJ
    rw [← fO] at kJ
    exact Prod.ext fO ((abJz _).injective kJ)
  · intro p hp
    exact ⟨hp.1, abJA (hbound hp.1) hp.2⟩
  · intro p hp
    exact abJB (hbound hp.1) hp.2
  · intro p hp he
    apply Prod.ext
    · rfl
    change max p.2 ((p.2 + h p.1) / 2) = p.2
    exact max_eq_left (by linarith [(hbound hp.1).2])
  · intro p hp he
    apply Prod.ext
    · rfl
    change max p.2 ((p.2 + h p.1) / 2) = p.2
    rw [he, add_zero]
    exact max_eq_left (by linarith [hp.2.1])
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {E F : Type*}
  [Qb E] [Qf ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qf ℝ F] [FiniteDimensional ℝ F]
theorem m5l
    (L : E ≃ᴬ[ℝ] F) {f : E → E} {U : Set E}
    (hf : k7 f U) :
    k7 (fun y => L (f (L.symm y))) (L.symm ⁻¹' U) := by
  have hi := adV L.symm.toContinuousAffineMap isOpen_univ
  have ho := adV L.toContinuousAffineMap isOpen_univ
  have h := ho.comp (hf.comp hi)
  simpa only [preimage_univ, inter_univ, univ_inter, Function.comp_def,
    ContinuousAffineEquiv.coe_toContinuousAffineMap] using h
theorem abJW
    {X ι : Type*} [Qe X]
    (L : E ≃ᴬ[ℝ] F) (c : ι → Qa X E)
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz E)
    (hcover : (⋃ i, (c i).source) = univ)
    (d : Qa X E) (hd : d.source = univ)
    (Q : Set X) (hQ : Qg Q)
    (cf0 : ∀ (a : ι → Qa X F),
      (∀ i j, (a i).symm.trans (a j) ∈ jz F) →
      (⋃ i, (a i).source) = univ →
      ∀ (b : Qa X F), b.source = univ →
      ∀ K : Set X, Qg K →
      ∃ (G : X ≃ₜ X) (U S : Set X), IsOpen U ∧ Qg S ∧
        EqOn G id Sᶜ ∧ K ⊆ U ∧
        ∀ i, k7 ((b ∘ G) ∘ (a i).symm)
          ((a i).target ∩ (a i).symm ⁻¹' U)) :
    ∃ (G : X ≃ₜ X) (U S : Set X), IsOpen U ∧ Qg S ∧
      EqOn G id Sᶜ ∧ Q ⊆ U ∧
      ∀ i, k7 ((d ∘ G) ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' U) := by
  let a : ι → Qa X F := fun i => (c i).transHomeomorph L.toHomeomorph
  let b : Qa X F := d.transHomeomorph L.toHomeomorph
  have hac : ∀ i j, (a i).symm.trans (a j) ∈ jz F := by
    intro i j
    obtain ⟨hij, hji⟩ := (aTW E _).mp (lV i j)
    apply (aTW F _).mpr
    constructor
    · change k7
        (fun y => L ((c j) ((c i).symm (L.symm y))))
        (L.symm ⁻¹' ((c i).symm.trans (c j)).source)
      exact m5l L hij
    · change k7
        (fun y => L ((c i) ((c j).symm (L.symm y))))
        (L.symm ⁻¹' ((c i).symm.trans (c j)).target)
      exact m5l L hji
  obtain ⟨G, U, S, hU, hS, hfix, hQU, hpl⟩ :=
    cf0 a hac hcover b hd Q hQ
  refine ⟨G, U, S, hU, hS, hfix, hQU, ?_⟩
  intro i
  have wL := m5l L.symm (hpl i)
  change k7
    (fun x => L.symm (L (d (G ((c i).symm (L.symm (L x)))))))
    {x | L.symm (L x) ∈ (c i).target ∧ (c i).symm (L.symm (L x)) ∈ U} at wL
  simpa only [L.symm_apply_apply, Function.comp_def, Set.preimage, Set.inter_def,
    Set.mem_ofPred_eq] using wL
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X Y Z : Type*} [Qe X] [Qe Y]
  [Qe Z] {ι κ ν : Type*}
  {R : Set X} {T : Set Y} {S : Set Z} {U : Set R} {W : Set T}
theorem aIT.comp
    {e : ι → Qa X (Fin 3 → ℝ)}
    {d : κ → Qa Y (Fin 3 → ℝ)}
    {c : ν → Qa Z (Fin 3 → ℝ)}
    {f : C(R, T)} {g : C(T, S)}
    (hg : aIT d c g W) (hf : aIT e d f U) :
    aIT e c (g.comp f) (U ∩ f ⁻¹' W) := by
  classical
  refine ⟨hf.bh2, hg.ciT,
    hf.acq.inter (hg.acq.preimage f.continuous), ?_⟩
  intro x hx
  obtain ⟨i, j, K, V, F, hK, hV, hxV, hVU, hVi, hVK, hKt, hKU, hF, aos⟩ :=
    hf.coordinates x hx.1
  obtain ⟨j', l, L, Vg, G, _, hVg, abNH, m6i, hVgj, hVgL, _, _, _, axV⟩ :=
    hg.coordinates (f x) hx.2
  let q : (Fin 3 → ℝ) → R := fun z =>
    if hz : (e i).symm z ∈ R then ⟨(e i).symm z, hz⟩ else x
  have abR (z : Fin 3 → ℝ) (hz : z ∈ K.space) : (q z : X) = (e i).symm z := by
    obtain ⟨y, _, hy⟩ := hKU hz
    have hzR : (e i).symm z ∈ R := hy ▸ y.property
    simp only [q, dif_pos hzR]
  have hqU (z : Fin 3 → ℝ) (hz : z ∈ K.space) : q z ∈ U := by
    obtain ⟨y, hy, heq⟩ := hKU hz
    have hqy : q z = y := Subtype.ext ((abR z hz).trans heq.symm)
    rwa [hqy]
  have hqi (z : Fin 3 → ℝ) (hz : z ∈ K.space) : (q z : X) ∈ (e i).source := by
    rw [abR z hz]
    exact (e i).map_target (hKt hz)
  have heq (z : Fin 3 → ℝ) (hz : z ∈ K.space) : e i (q z) = z := by
    rw [abR z hz, (e i).right_inv (hKt hz)]
  have bZr (y : R) (hy : (y : X) ∈ (e i).source)
      (hyK : e i y ∈ K.space) : q (e i y) = y := by
    apply Subtype.ext
    rw [abR _ hyK, (e i).left_inv hy]
  have hq : Ql q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (((e i).symm.continuousOn.mono hKt).congr abR)
  have hxK : e i x ∈ K.space := hVK (mem_image_of_mem _ hxV)
  let xK : K.space := ⟨e i x, hxK⟩
  let O : Set K.space := (fun z => f (q z)) ⁻¹' Vg
  have hO : IsOpen O := hVg.preimage
    (f.continuous.comp (hq.comp_continuous continuous_subtype_val (fun z => z.property)))
  have xQ : xK ∈ O := by
    change f (q (e i x)) ∈ Vg
    rw [bZr x (hVi hxV) hxK]
    exact abNH
  obtain ⟨N, V', hN, hNK, hV', hxV', iV6, hNO⟩ :=
    K.a7f hK xK hO xQ
  have iZb (z : Fin 3 → ℝ) (hz : z ∈ N.space) : f (q z) ∈ Vg :=
    hNO (show (⟨z, hNK hz⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hz)
  have hqf : Ql (fun z => f (q z)) N.space :=
    (f.continuous.comp_continuousOn hq).mono hNK
  have hqfj (z : Fin 3 → ℝ) (hz : z ∈ N.space) : (f (q z) : Y) ∈ (d j).source :=
    (aos (q z) (hqi z (hNK hz)) ((heq z (hNK hz)).symm ▸ hNK hz)).1
  have abNL : e5 d (fun z => (f (q z) : Y)) N.space := by
    refine ⟨continuous_subtype_val.comp_continuousOn hqf, ?_⟩
    intro z
    refine ⟨j, N, univ, hN, subset_rfl, isOpen_univ, mem_univ _, ?_,
      fun y hy => hqfj y hy, ?_⟩
    · rintro y ⟨z, _, rfl⟩
      exact z.property
    · apply (hF.restrict N hN hNK).congr
      intro y hy
      have h := (aos (q y) (hqi y (hNK hy))
        ((heq y (hNK hy)).symm ▸ hNK hy)).2
      rwa [heq y (hNK hy)] at h
  have ax9 (z : Fin 3 → ℝ) (hz : z ∈ N.space) :
      (g (f (q z)) : Z) ∈ (c l).source :=
    (axV (f (q z)) (hVgj (iZb z hz))
      (hVgL (mem_image_of_mem _ (iZb z hz)))).1
  have cpG : fF (fun z => c l (g (f (q z)))) N.space :=
    hg.dIF N hN (fun z => f (q z)) hqf abNL
      (fun z hz => m6i (iZb z hz)) l ax9
  obtain ⟨O', hO', iV7⟩ := isOpen_induced_iff.mp hV'
  let m6j : Set R := V ∩ (fun y : R => e i y) ⁻¹' O'
  have bhp : IsOpen m6j := by
    have hei : Ql (fun y : R => e i y) V :=
      (e i).continuousOn.comp continuous_subtype_val.continuousOn hVi
    exact hei.isOpen_inter_preimage hV hO'
  have m6k (y : R) (hy : y ∈ m6j) : e i y ∈ N.space := by
    apply iV6
    refine ⟨⟨e i y, hVK (mem_image_of_mem _ hy.1)⟩, ?_, rfl⟩
    rw [← iV7]
    exact hy.2
  refine ⟨i, l, N, m6j, fun z => c l (g (f (q z))), hN, bhp, ?_, ?_,
    fun y hy => hVi hy.1, ?_, fun z hz => hKt (hNK hz), ?_, cpG, ?_⟩
  · refine ⟨hxV, ?_⟩
    have hx' := hxV'
    rw [← iV7] at hx'
    exact hx'
  · intro y hy
    refine ⟨hVU hy.1, ?_⟩
    have h := m6i (iZb (e i y) (m6k y hy))
    rwa [bZr y (hVi hy.1) (hNK (m6k y hy))] at h
  · rintro z ⟨y, hy, rfl⟩
    exact m6k y hy
  · intro z hz
    exact ⟨q z, ⟨hqU z (hNK hz), m6i (iZb z hz)⟩, abR z (hNK hz)⟩
  · intro y hy hyN
    have hqy := bZr y hy (hNK hyN)
    refine ⟨?_, ?_⟩
    · simpa only [ContinuousMap.comp_apply, hqy] using ax9 (e i y) hyN
    · change c l (g (f (q (e i y)))) = c l (g (f y))
      rw [hqy]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
section abKq
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
def awr (x : (ι → ℝ) × (κ → ℝ)) :
    lY ι κ L := (x.1, QuotientAddGroup.mk x.2)
def bD1 (r : ℝ) : Set (lY ι κ L) :=
  awr ι κ L ''
    (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) r)
def aCn (r : ℝ) : Set (lY ι κ L) :=
  awr ι κ L ''
    (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) r)
variable {α : Type*}
structure aQR
    (e : α → Qa (lY ι κ L) V3)
    (h : Qa ((ι → ℝ) × (κ → ℝ)) V3) where
  cEw : InjOn (awr ι κ L)
    (closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2)
  index : α
  contains : ∀ x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2,
    awr ι κ L x ∈ (e index).source
  formula : ∀ x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2,
    e index (awr ι κ L x) = h x
structure dgT
    (e : α → Qa (lY ι κ L) V3)
    (T : Set (lY ι κ L)) where
  region : Set (lY ι κ L)
  compact : Qg region
  bem : bD1 ι κ L 1 ⊆ region
  iQC : region ⊆ bD1 ι κ L 2
  mOF : region ⊆ awr ι κ L ''
    (closedBall (0 : ι → ℝ) 1 ×ˢ ball (0 : κ → ℝ) 2)
  mOG :
    (Subtype.val : p7 ι κ L → lY ι κ L) ⁻¹'
      bD1 ι κ L 1 ⊆
        interior ((Subtype.val : p7 ι κ L →
          lY ι κ L) ⁻¹' region)
  frontier_eq : frontier region = T ∪ aCn ι κ L (3 / 2)
  gTx : region ∩ frontier (p7 ι κ L) =
    aCn ι κ L (3 / 2)
  sphere : oG e (frontier region)
end abKq
section dO
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
structure dID
    (L : Submodule ℤ V2) {α : Type*}
    (e : α → Qa (lY (Fin 1) (Fin 2) L) V3) where
  surface : Set (lY (Fin 1) (Fin 2) L)
  parametrization : (closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1) ≃ₜ surface
  map : V1 × V2 → lY (Fin 1) (Fin 2) L
  map_eq : ∀ x : closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1,
    map x = (parametrization x : lY (Fin 1) (Fin 2) L)
  afd : e5 e map
    (closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1)
  inside : surface ⊆ bD1 (Fin 1) (Fin 2) L 2 \
    bD1 (Fin 1) (Fin 2) L 1
  iQw : surface ⊆ awr (Fin 1) (Fin 2) L ''
    (closedBall (0 : V1) 1 ×ˢ ball (0 : V2) 2)
  brW : ∀ x ∈ sphere (0 : V1) 1 ×ˢ sphere (0 : V2) 1,
    map x = (x.1, QuotientAddGroup.mk ((3 / 2 : ℝ) • x.2))
  e16 : ∀ x : closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1,
    (parametrization x : lY (Fin 1) (Fin 2) L) ∈
        frontier (p7 (Fin 1) (Fin 2) L) ↔
      (x : V1 × V2).1 ∈ sphere (0 : V1) 1
structure dYE
    (L : Submodule ℤ V1) {α : Type*}
    (e : α → Qa (lY (Fin 2) (Fin 1) L) V3) where
  surface : Bool → Set (lY (Fin 2) (Fin 1) L)
  parametrization : ∀ b, closedBall (0 : V2) 1 ≃ₜ surface b
  map : Bool → V2 → lY (Fin 2) (Fin 1) L
  map_eq : ∀ b (x : closedBall (0 : V2) 1),
    map b x = (parametrization b x : lY (Fin 2) (Fin 1) L)
  afd : ∀ b, e5 e (map b) (closedBall (0 : V2) 1)
  inside : ∀ b, surface b ⊆ bD1 (Fin 2) (Fin 1) L 2 \
    bD1 (Fin 2) (Fin 1) L 1
  iQw : ∀ b, surface b ⊆ awr (Fin 2) (Fin 1) L ''
    (closedBall (0 : V2) 1 ×ˢ ball (0 : V1) 2)
  disjoint : Disjoint (surface false) (surface true)
  brW : ∀ b x, x ∈ sphere (0 : V2) 1 →
    map b x = (x, QuotientAddGroup.mk (fun _ : Fin 1 =>
      if b then (3 / 2 : ℝ) else -(3 / 2 : ℝ)))
  e16 : ∀ b (x : closedBall (0 : V2) 1),
    (parametrization b x : lY (Fin 2) (Fin 1) L) ∈
        frontier (p7 (Fin 2) (Fin 1) L) ↔
      (x : V2) ∈ sphere (0 : V2) 1
def mOA
    (L : Submodule ℤ V2) {α : Type*}
    (e : α → Qa (lY (Fin 1) (Fin 2) L) V3) : Prop :=
  j3 e (p7 (Fin 1) (Fin 2) L) →
    ∀ h : Qa (V1 × V2) V3,
      closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source →
        ∀ N : Set (V1 × V2), IsOpen N →
          frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ⊆ N →
            k7 h (h.source ∩ N) →
              Nonempty (aQR (Fin 1) (Fin 2) L e h) →
                ∃ T : dID L e,
                  Nonempty (dgT (Fin 1) (Fin 2) L e T.surface)
def kg6
    (L : Submodule ℤ V1) {α : Type*}
    (e : α → Qa (lY (Fin 2) (Fin 1) L) V3) : Prop :=
  j3 e (p7 (Fin 2) (Fin 1) L) →
    ∀ h : Qa (V2 × V1) V3,
      closedBall (0 : V2) 1 ×ˢ (univ : Set V1) ⊆ h.source →
        ∀ N : Set (V2 × V1), IsOpen N →
          frontier (closedBall (0 : V2) 1 ×ˢ (univ : Set V1)) ⊆ N →
            k7 h (h.source ∩ N) →
              Nonempty (aQR (Fin 2) (Fin 1) L e h) →
                ∃ T : dYE L e,
                  Nonempty (dgT (Fin 2) (Fin 1) L e
                    (⋃ b, T.surface b))
def q0d : Prop :=
  (∀ (L : Submodule ℤ V2) [Qm L], IsZLattice ℝ L →
    ∀ (α : Type) (e : α →
      Qa (lY (Fin 1) (Fin 2) L) V3),
      mOA L e) ∧
  (∀ (L : Submodule ℤ V1) [Qm L], IsZLattice ℝ L →
    ∀ (α : Type) (e : α →
      Qa (lY (Fin 2) (Fin 1) L) V3),
      kg6 L e)
def khK : Prop :=
  ∀ R : Set V3, Qg R →
    j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R →
      ∀ S : Set V3, S ⊆ frontier R →
        ∀ gamma : sphere (0 : V2) 1 ≃ₜ S, gamma.f8 →
          ∀ F : C(closedBall (0 : V2) 1, R),
            (∀ x : sphere (0 : V2) 1,
              (F ⟨x, sphere_subset_closedBall x.property⟩ : V3) = (gamma x : V3)) →
            ∃ (D : Set V3) (b : closedBall (0 : V2) 1 ≃ₜ D),
              Qg D ∧ D ⊆ R ∧ b.f8 ∧
              (∀ x : sphere (0 : V2) 1,
                (b ⟨x, sphere_subset_closedBall x.property⟩ : V3) = (gamma x : V3)) ∧
              ∀ x : closedBall (0 : V2) 1,
                (b x : V3) ∈ frontier R ↔ (x : V2) ∈ sphere (0 : V2) 1
def gTu : Prop :=
  q0d ∧ khK
end dO
section Prime
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) {α : Type*}
structure aiV
    (e : α → Qa (lY ι κ L) V3)
    (D : Set (lY ι κ L)) where
  ball : adW e D (frontier D)
  a0c : D ⊆ p7 ι κ L
  position :
    (Fintype.card ι = 0 ∧ D ⊆ interior (p7 ι κ L)) ∨
    ((Fintype.card ι = 1 ∨ Fintype.card ι = 2) ∧
      bD1 ι κ L 1 ⊆ D ∧ D ⊆ bD1 ι κ L 2 ∧
      D ⊆ awr ι κ L ''
        (closedBall (0 : ι → ℝ) 1 ×ˢ Metric.ball (0 : κ → ℝ) 2) ∧
      (Subtype.val : p7 ι κ L → lY ι κ L) ⁻¹'
        bD1 ι κ L 1 ⊆
          interior ((Subtype.val : p7 ι κ L →
            lY ι κ L) ⁻¹' D) ∧
      D ∩ frontier (p7 ι κ L) = aCn ι κ L (3 / 2))
def ccO
    (e : α → Qa (lY ι κ L) V3) : Prop :=
  Fintype.card ι + Fintype.card κ = 3 → Fintype.card ι ≤ 2 →
    ∀ [Qm L], IsZLattice ℝ L →
      j3 e (p7 ι κ L) →
        ∀ D : Set (lY ι κ L),
          Nonempty (aiV ι κ L e D) →
            ∃ (charts : Set (Qa (lY ι κ L) V3))
              (N : Set (lY ι κ L)),
              IsOpen N ∧ D ∪ frontier (p7 ι κ L) ⊆ N ∧
              alo (fun c : charts => (c :
                Qa (lY ι κ L) V3))
                (p7 ι κ L) ∧
              aIT e (fun c : charts => (c :
                Qa (lY ι κ L) V3))
                (ContinuousMap.id (p7 ι κ L))
                ((Subtype.val : p7 ι κ L →
                  lY ι κ L) ⁻¹' N) ∧
              aIT (fun c : charts => (c :
                Qa (lY ι κ L) V3)) e
                (ContinuousMap.id (p7 ι κ L))
                ((Subtype.val : p7 ι κ L →
                  lY ι κ L) ⁻¹' N)
end Prime
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [Qm L]
theorem m5N
    (hdim : Fintype.card ι + Fintype.card κ = 3) :
    ∃ d : ((ι → ℝ) × (κ → ℝ)) →
        Qa (lY ι κ L) (Fin 3 → ℝ),
      (∀ x, ∃ j, x ∈ (d j).source) ∧
      (∀ i j, (d i).symm.trans (d j) ∈ jz (Fin 3 → ℝ)) ∧
      ∀ j, ∃ a : (Fin 3 → ℝ) ≃ᴬ[ℝ] ((ι → ℝ) × (κ → ℝ)),
        ∀ z ∈ (d j).target,
          (d j).symm z = ((a z).1, QuotientAddGroup.mk (a z).2) := by
  let p : ((ι → ℝ) × (κ → ℝ)) →+ lY ι κ L :=
    (AddMonoidHom.id (ι → ℝ)).prodMap (QuotientAddGroup.mk' L.toAddSubgroup)
  have hq : IsCoveringMap
      (QuotientAddGroup.mk : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup)) :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap
  have hp : IsLocalHomeomorph p := hq.id_prod.isLocalHomeomorph
  have hsurj : Function.Surjective p := by
    rintro ⟨x, y⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(x, z), rfl⟩
  let a : ((ι → ℝ) × (κ → ℝ)) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofFinrankEq _ _ (by
      simpa only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        Fintype.card_fin] using hdim)).toContinuousLinearEquiv.toContinuousAffineEquiv
  obtain ⟨d, ch3, c5a, m5O⟩ :=
    p.rkK hp hsurj a
  exact ⟨d, ch3, c5a, fun j => ⟨a.symm, fun z _ => m5O j z⟩⟩
theorem abKK [IsEmpty ι]
    (hdim : Fintype.card κ = 3) :
    ∃ d : ((ι → ℝ) × (κ → ℝ)) →
        Qa (lY ι κ L) (Fin 3 → ℝ),
      aex ι κ L d := by
  obtain ⟨d, ch3, c5a, m5O⟩ :=
    m5N ι κ L (by simpa using hdim)
  have hdomain : p7 ι κ L = univ := by
    ext x
    have hx : x.1 = 0 := Subsingleton.elim _ _
    simp [p7, hx]
  refine ⟨d, ⟨?_, m5O⟩⟩
  rw [hdomain]
  exact {
    cover := ch3
    compatible := c5a
    closed := isClosed_univ
    halfspace := by
      intro x hx
      simp only [frontier_univ, mem_empty_iff_false] at hx
  }
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
  {α β : Type*}
def cMU [Qm L] [IsZLattice ℝ L]
    (e : α → Qa (lY ι κ L) (Fin 3 → ℝ))
    (d : β → Qa (lY ι κ L) (Fin 3 → ℝ)) :
    Prop :=
  Fintype.card ι + Fintype.card κ = 3 → Fintype.card ι ≤ 2 →
    aex ι κ L d →
      alo e (p7 ι κ L) →
        alo d (p7 ι κ L) →
          ∀ phi : C(abh ι κ L, abh ι κ L),
            aa8 e d (acD ι κ L phi) →
              phi ⁻¹' agD ι κ L = agD ι κ L →
                Nonempty ((ContinuousMap.id (abh ι κ L)).HomotopyRel phi
                  (agD ι κ L)) →
                  ∃ g : abh ι κ L ≃ₜ abh ι κ L,
                    bbz e d
                      (bjS ι κ L g) ∧
                    Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩
                      (agD ι κ L)) ∧
                    Nonempty ((ContinuousMap.id (abh ι κ L)).HomotopyRel
                      ⟨g, g.continuous⟩ (agD ι κ L))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
noncomputable def dJP (R epsilon z : ℝ) : ℝ :=
  max 0 ((epsilon / R) * (R - |z|))
noncomputable def c5N (R epsilon t z : ℝ) : ℝ :=
  max (-dJP R epsilon z)
    (min t (dJP R epsilon z))
theorem riZ {R epsilon : ℝ} (hR : 0 < R)
    (hepsilon : 0 ≤ epsilon) (z : ℝ) :
    dJP R epsilon z ∈ Icc 0 epsilon := by
  refine ⟨le_max_left _ _, max_le hepsilon ?_⟩
  calc
    (epsilon / R) * (R - |z|) ≤ (epsilon / R) * R :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (abs_nonneg _))
        (div_nonneg hepsilon hR.le)
    _ = epsilon := div_mul_cancel₀ _ hR.ne'
theorem rhN {R epsilon : ℝ} (hR : 0 < R)
    (hepsilon : 0 ≤ epsilon) (t z : ℝ) :
    c5N R epsilon t z ∈ Icc (-epsilon) epsilon := by
  have ha := riZ hR hepsilon z
  refine ⟨(neg_le_neg ha.2).trans (le_max_left _ _), ?_⟩
  exact max_le ((neg_nonpos.mpr ha.1).trans hepsilon)
    ((min_le_right _ _).trans ha.2)
theorem abHd {R epsilon t : ℝ} (hR : 0 < R)
    (hepsilon : 0 ≤ epsilon) (ht : t ∈ Icc (-epsilon) epsilon) :
    c5N R epsilon t 0 = t := by
  have ha : dJP R epsilon 0 = epsilon := by
    simp only [dJP, abs_zero, sub_zero,
      div_mul_cancel₀ _ hR.ne', max_eq_right hepsilon]
  rw [c5N, ha, min_eq_left ht.2, max_eq_right ht.1]
theorem abES {R epsilon : ℝ}
    (hR : 0 < R) (hepsilon : 0 ≤ epsilon) (t z : ℝ) (hz : R ≤ |z|) :
    c5N R epsilon t z = 0 := by
  have ha : dJP R epsilon z = 0 := by
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg hepsilon hR.le) (sub_nonpos.mpr hz))
  simp only [c5N, ha, neg_zero, max_eq_left (min_le_right t 0)]
theorem abEQ {R epsilon : ℝ} (hR : 0 < R)
    (hepsilon : 0 ≤ epsilon) (z : ℝ) :
    c5N R epsilon 0 z = 0 := by
  have ha := (riZ hR hepsilon z).1
  simp only [c5N, min_eq_left ha, max_eq_right (neg_nonpos.mpr ha)]
theorem abHe {R epsilon : ℝ} (hR : 0 < R)
    (hepsilon : 0 ≤ epsilon) (z w : ℝ) :
    |dJP R epsilon z - dJP R epsilon w| ≤
      (epsilon / R) * |z - w| := by
  have hratio : 0 ≤ epsilon / R := div_nonneg hepsilon hR.le
  apply (abs_max_sub_max_le_max 0 ((epsilon / R) * (R - |z|))
    0 ((epsilon / R) * (R - |w|))).trans
  apply max_le
  · simpa only [sub_self, abs_zero] using mul_nonneg hratio (abs_nonneg (z - w))
  · have heq : (epsilon / R) * (R - |z|) - (epsilon / R) * (R - |w|) =
        (epsilon / R) * (|w| - |z|) := by ring
    rw [heq, abs_mul, abs_of_nonneg hratio]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [abs_sub_comm w z] using abs_abs_sub_abs_le_abs_sub w z) hratio
theorem abEV {R epsilon : ℝ} (hR : 0 < R)
    (hepsilon : 0 ≤ epsilon) (t z w : ℝ) :
    |c5N R epsilon t z - c5N R epsilon t w| ≤
      (epsilon / R) * |z - w| := by
  have ha := abHe hR hepsilon z w
  have hnonneg := mul_nonneg (div_nonneg hepsilon hR.le) (abs_nonneg (z - w))
  have hmin : |min t (dJP R epsilon z) -
      min t (dJP R epsilon w)| ≤ (epsilon / R) * |z - w| := by
    apply (abs_min_sub_min_le_max t _ t _).trans
    exact max_le (by simpa only [sub_self, abs_zero] using hnonneg) ha
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le ?_ hmin
  simpa only [neg_sub_neg, abs_sub_comm] using ha
variable {E : Type*} [Qb E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem abEO
    {S : Set E} {t z : E → ℝ} (ht : fF t S)
    (hz : fF z S) (R epsilon : ℝ) :
    fF (fun x => c5N R epsilon (t x) (z x)) S := by
  have abHf : fF (fun x => -z x) S :=
    hz.postcomp (-ContinuousAffineMap.id ℝ ℝ)
  have habs : fF (fun x => |z x|) S := by
    apply (hz.cdm.add abHf.cdm).congr
    intro x _
    change max 0 (z x) + max 0 (-z x) = |z x|
    by_cases hx : 0 ≤ z x
    · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
    · have hx' : z x ≤ 0 := (lt_of_not_ge hx).le
      rw [max_eq_left hx', max_eq_right (neg_nonneg.mpr hx'), zero_add, abs_of_nonpos hx']
  have dyH : fF
      (fun x => dJP R epsilon (z x)) S :=
    (habs.postcomp ((epsilon / R) •
      (ContinuousAffineMap.const ℝ ℝ R - ContinuousAffineMap.id ℝ ℝ))).cdm
  have ri0 : fF
      (fun x => -dJP R epsilon (z x)) S :=
    dyH.postcomp (-ContinuousAffineMap.id ℝ ℝ)
  have hmin := ht.min dyH
  apply ((hmin.sub ri0).cdm.add ri0).congr
  intro x _
  let a := dJP R epsilon (z x)
  change max 0 (min (t x) a - -a) + -a = max (-a) (min (t x) a)
  by_cases hx : -a ≤ min (t x) a
  · rw [max_eq_right (sub_nonneg.mpr hx), max_eq_right hx]
    ring
  · have hx' : min (t x) a ≤ -a := (lt_of_not_ge hx).le
    rw [max_eq_left (sub_nonpos.mpr hx'), max_eq_left hx', zero_add]
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
namespace PoincareMT.aY
private theorem rlV :
    SimplyConnectedSpace (sphere (0 : Fin 3 → ℝ) 1) ∧
      Qk (sphere (0 : Fin 3 → ℝ) 1) := by
  let c : (Fin 3 → ℝ) ≃L[ℝ] Qc ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := PoincareMT.Proofs.M02.Topology.b8J c
  let : SimplyConnectedSpace (sphere (0 : Qc ℝ (Fin 3)) 1) :=
    PoincareMT.Proofs.M02.c2N (by simp)
  let : Qk (sphere (0 : Qc ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (H := Qc ℝ (Fin 2))
      (M := sphere (0 : Qc ℝ (Fin 3)) 1)
  exact ⟨H.toHomotopyEquiv.simplyConnectedSpace,
    H.isOpenEmbedding.locallyPathConnectedSpace⟩
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [Qm L]
  {α : Type*}
  {d : α → Qa (lY ι κ L) (Fin 3 → ℝ)}
  {S : Set (lY ι κ L)}
omit [Fintype ι] [Fintype κ] in
theorem oG.iMS
    (s : oG d S) :
    ∃ l : C(sphere (0 : Fin 3 → ℝ) 1, (ι → ℝ) × (κ → ℝ)),
      Function.Injective l ∧
      ∀ x, ((l x).1, QuotientAddGroup.mk (l x).2) =
        (s.parametrization x : lY ι κ L) := by
  classical
  let : SimplyConnectedSpace (sphere (0 : Fin 3 → ℝ) 1) :=
    rlV.1
  let : Qk (sphere (0 : Fin 3 → ℝ) 1) :=
    rlV.2
  let q : (κ → ℝ) → ((κ → ℝ) ⧸ L.toAddSubgroup) := QuotientAddGroup.mk
  have hq : IsCoveringMap q :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap
  let p : ((ι → ℝ) × (κ → ℝ)) → lY ι κ L := Prod.map id q
  have hp : IsCoveringMap p := hq.id_prod
  let f : C(sphere (0 : Fin 3 → ℝ) 1, lY ι κ L) :=
    ⟨fun x => (s.parametrization x : lY ι κ L),
      continuous_subtype_val.comp s.parametrization.continuous⟩
  let x0 : sphere (0 : Fin 3 → ℝ) 1 := Classical.choice inferInstance
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (f x0).2
  have hbase : p ((f x0).1, z) = f x0 := Prod.ext rfl hz
  obtain ⟨l, ⟨_, hl⟩, _⟩ := hp.existsUnique_continuousMap_lifts f x0 ((f x0).1, z) hbase
  have hpoint (x : sphere (0 : Fin 3 → ℝ) 1) : p (l x) = f x := congrFun hl x
  refine ⟨l, ?_, fun x => hpoint x⟩
  intro x y hxy
  apply s.parametrization.injective
  apply Subtype.ext
  exact (hpoint x).symm.trans ((congrArg p hxy).trans (hpoint y))
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} {a : ℝ}
  (ha : 0 < a) (ha1 : a < 1) (B : ahm A)
noncomputable def kbe : ahm A := by
  let e := dfR ha ha1
  let f := B.map ∘ e
  let g := e.symm ∘ B.inverse
  have hf : Qi (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    B.agA.comp e.contMDiff.contMDiffOn (kbf ha ha1)
  have hsub : f '' Metric.ball 0 2 ⊆ B.map '' Metric.ball 0 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem _ (kbf ha ha1 hx)
  have hg : Qi (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    e.symm.contMDiff.comp_contMDiffOn (B.yF.mono hsub)
  have hleft : LeftInvOn g f (Metric.ball 0 2) := by
    intro x hx
    change e.symm (B.inverse (B.map (e x))) = x
    rw [B.tA (kbf ha ha1 hx), e.symm_apply_apply]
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
theorem aagn :
    (kbe ha ha1 B).closedBall = B.closedBall := by
  change (B.map ∘ dfR ha ha1) '' Metric.closedBall 0 1 = _
  rw [image_comp, aago]
  rfl
theorem aagp :
    (kbe ha ha1 B).map '' Metric.ball 0 2 ⊆
      B.map '' Metric.ball 0 2 := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨dfR ha ha1 x, kbf ha ha1 hx, rfl⟩
theorem aagq (z : aZ) {s : ℝ} (hs : |s| ≤ a / 8) :
    (kbe ha ha1 B).map ((1 + s) • z.val) =
      B.map ((1 + s / a) • z.val) := by
  change B.map (dfR ha ha1 ((1 + s) • z.val)) = _
  rw [aagr ha ha1 z hs]
theorem z87
    (b : Qa cZ A.carrier)
    (hb : Qi (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qi (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hbs : Metric.closedBall 0 1 ⊆ b.source) :
    ∃ (r : ℝ) (D : ahm A),
      0 < r ∧ r < 1 / 2 ∧ D.closedBall = b '' Metric.closedBall 0 1 ∧
      D.map '' Metric.ball 0 2 ⊆ b.target ∧
      ∀ (z : aZ) (s : ℝ), |s| < r →
        D.map ((1 + s) • z.val) = b ((1 + s) • z.val) := by
  obtain ⟨a, B, ha, ha1, hB, hBt, ads⟩ :=
    qGt b hb hbi hbs
  refine ⟨a / 8, kbe ha ha1 B, by positivity, by linarith,
    (aagn ha ha1 B).trans hB,
    (aagp ha ha1 B).trans hBt, ?_⟩
  intro z s hs
  have hsa : -(1 / 8) < s / a := (lt_div_iff₀ ha).mpr (by
    have h := (abs_lt.mp hs).1
    linarith)
  rw [aagq ha ha1 B z hs.le,
    ads z (1 + s / a) (by linarith)]
  congr 2
  field_simp
  ring
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qe M]
  [Qh (Qc ℝ (Fin 3)) M] [T2Space M]
omit [T2Space M] in
theorem aaaI {U V : Set M} (hU : IsOpen U)
    (hUnc : ¬ Qg U) (C : ae2 V)
    (D : ae2 (U ∩ V)) : ¬ Qg (U ∪ V) := by
  classical
  intro hcompact
  have hVU : ¬ V ⊆ U := by
    intro h
    exact hUnc (by simpa only [Set.union_eq_self_of_subset_right h] using hcompact)
  obtain ⟨x, hxV, hxU⟩ := Set.not_subset.mp hVU
  let K₀ : Set M := (U ∪ V) \ U
  have hK₀ : Qg K₀ := hcompact.inter_right hU.isClosed_compl
  have hK₀V : K₀ ⊆ Set.range (Subtype.val : V → M) := by
    rintro y ⟨hy, hyU⟩
    exact ⟨⟨y, hy.resolve_left hyU⟩, rfl⟩
  let L : Set V := Subtype.val ⁻¹' K₀
  have hL : Qg L :=
    IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK₀ hK₀V
  let K : Set (aZ × Set.Ioo (0 : ℝ) 1) := C.homeomorph ⁻¹' L
  have hK : Qg K := C.homeomorph.isCompact_preimage.mpr hL
  have hmem (z : aZ × Set.Ioo (0 : ℝ) 1) :
      z ∈ K ↔ (C.homeomorph z).val ∉ U := by
    change ((C.homeomorph z).val ∈ U ∪ V ∧ (C.homeomorph z).val ∉ U) ↔ _
    exact ⟨fun h => h.2, fun h => ⟨Or.inr (C.homeomorph z).property, h⟩⟩
  have hKne : K.Nonempty := by
    refine ⟨C.homeomorph.symm ⟨x, hxV⟩, (hmem _).mpr ?_⟩
    simpa only [C.homeomorph.apply_symm_apply] using hxU
  let e₁ : (Kᶜ : Set (aZ × Set.Ioo (0 : ℝ) 1)) ≃ₜ
      {y : V // y.val ∈ U} :=
    C.homeomorph.subtype (fun z => by
      change (z ∉ K) ↔ (C.homeomorph z).val ∈ U
      rw [hmem, not_not])
  let e₂ : {y : V // y.val ∈ U} ≃ₜ (U ∩ V : Set M) :=
    { toFun := fun y => ⟨y.val.val, y.property, y.val.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.2⟩, y.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let : ConnectedSpace aZ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  exact (z7I hK hKne).false
    ((e₁.trans e₂).trans D.homeomorph.symm)
variable [Qn (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
  {g : RiemannianMetric 3 M}
omit [T2Space M] in
theorem aaaL (C : aKh g)
    (hcap : ¬ Qg C.cap.carrier) : ¬ Qg C.carrier := by
  rw [C.aCZ_union]
  exact aaaI C.cap.rO hcap C.iG.cylinder
    C.aJb.b1q
omit [T2Space M] in
theorem aaaM
    (x : M) (hx : Qg (connectedComponent x))
    (C : aKh g) (hcap : ¬ Qg C.cap.carrier) :
    ¬ connectedComponent x ⊆ C.carrier := by
  intro hsub
  have heq : C.carrier = connectedComponent x :=
    Set.Subset.antisymm
      (C.connected.subset_connectedComponent (hsub mem_connectedComponent)) hsub
  exact aaaL C hcap (heq.symm ▸ hx)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
theorem aahX
    (B : ahm aQM.{u}) :
    ∃ d : Qj (𝓡 3) (𝓡 3)
      aQM.{u}.carrier aQM.{u}.carrier ∞,
    ∃ R : ℝ, 0 < R ∧
      d (B.map 0) = ULift.up 0 ∧
      ∀ y : aQM.{u}.carrier, R ≤ ‖y.down‖ → d y = y := by
  let R : ℝ := ‖(B.map 0).down‖ + 1
  let O : Set aQM.{u}.carrier := {y | ‖y.down‖ < R}
  have hR : 0 < R := by dsimp only [R]; positivity
  have hO : IsOpen O := isOpen_lt
    (continuous_norm.comp continuous_uliftDown) continuous_const
  have heq : (ULift.up : cZ → aQM.{u}.carrier) ''
      Metric.ball 0 R = O := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ‖x‖ < R
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    · intro hy
      refine ⟨y.down, ?_, rfl⟩
      change ‖y.down‖ < R at hy
      simpa only [Metric.mem_ball, dist_zero_right] using hy
  have hconn : IsPreconnected O := by
    rw [← heq]
    exact (convex_ball (0 : cZ) R).isPreconnected.image _
      continuous_uliftUp.continuousOn
  have hp : B.map 0 ∈ O := by
    change ‖(B.map 0).down‖ < ‖(B.map 0).down‖ + 1
    linarith
  have hzero : (ULift.up 0 : aQM.{u}.carrier) ∈ O := by
    change ‖(0 : cZ)‖ < R
    simpa only [norm_zero] using hR
  obtain ⟨d, hd, hfix⟩ := qIW hO hconn
    (B.map 0) hp (ULift.up 0) hzero
  refine ⟨d, R, hR, hd, ?_⟩
  intro y hy
  exact hfix y (not_lt.mpr hy)
theorem aahY
    (B : ahm aQM.{u}) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ B.map '' Metric.closedBall 0 (3 / 2), ‖y.down‖ ≤ R := by
  have hc : Qg ((ULift.down : aQM.{u}.carrier → cZ) ''
      (B.map '' Metric.closedBall 0 (3 / 2))) :=
    (bGR B (3 / 2) (by norm_num)).image continuous_uliftDown
  obtain ⟨R, hR, hbound⟩ := hc.isBounded.exists_pos_norm_le
  exact ⟨R, hR, fun y hy => hbound y.down ⟨y, hy, rfl⟩⟩
theorem aahZ
    (B : ahm aQM.{u}) :
    ∃ d e : Qj (𝓡 3) (𝓡 3)
      aQM.{u}.carrier aQM.{u}.carrier ∞,
    ∃ L : cZ ≃L[ℝ] cZ,
    ∃ b R : ℝ,
      d (B.map 0) = ULift.up 0 ∧
      (L : cZ →L[ℝ] cZ) =
        fderiv ℝ (fun x => (d (B.map x)).down) 0 ∧
      0 < b ∧ b < 1 ∧ 0 < R ∧
      (∀ x : cZ, ‖x‖ ≤ 5 / 4 →
        (e (B.map x)).down = L (b • x)) ∧
      (∀ y : aQM.{u}.carrier, R ≤ ‖y.down‖ → e y = y) ∧
      (∀ y : aQM.{u}.carrier, R ≤ ‖y.down‖ → e.symm y = y) := by
  obtain ⟨d, R₀, hR₀, hd0, iIz⟩ := aahX B
  let D := dXd B d
  have hD0 : (D.map 0).down = 0 := congrArg ULift.down hd0
  obtain ⟨k, L, b, hL, hb, hb1, hinner, _, bML⟩ :=
    z73 D
  obtain ⟨S, hS, hbound⟩ := aahY D
  let e := d.trans k
  let R := max R₀ (S + 1)
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hfix (y : aQM.{u}.carrier) (hy : R ≤ ‖y.down‖) : e y = y := by
    change k (d y) = y
    rw [iIz y ((le_max_left _ _).trans hy)]
    apply bML y
    intro hymem
    have j4 := hbound y hymem
    have jG : S + 1 ≤ ‖y.down‖ := (le_max_right _ _).trans hy
    linarith
  refine ⟨d, e, L, b, R, hd0, hL, hb, hb1, hR, ?_, hfix, ?_⟩
  · intro x hx
    change (k (D.map x)).down = L (b • x)
    simpa only [hD0, zero_add] using hinner x hx
  · intro y hy
    apply e.injective
    change e (e.symm y) = e y
    rw [e.apply_symm_apply, hfix y hy]
theorem aacM
    (B : ahm aQM.{u}) :
    ∃ C : ae2 B.closedBallᶜ,
    ∃ L : cZ ≃L[ℝ] cZ,
    ∃ r R : ℝ, 0 < r ∧ r < R ∧
      (∀ z : aZ, ∀ t : ℝ, 1 < t → t ≤ 5 / 4 →
        C.inverse (B.map (t • z.val)) = (a4P L z, 1 - 1 / t)) ∧
      (∀ z : aZ, ∀ t : ℝ, 1 < t → t ≤ 5 / 4 →
        C.coordinate (a4P L z, 1 - 1 / t) = B.map (t • z.val)) ∧
      (∀ y : aQM.{u}.carrier, R ≤ ‖y.down‖ →
        C.inverse y = (aAq y.down, 1 - r / ‖y.down‖)) ∧
      (∀ z : aZ, ∀ s : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 → R ≤ r / (1 - s) →
        C.coordinate (z, s) = ULift.up ((r / (1 - s)) • z.val)) := by
  obtain ⟨d, e, L, b, R₀, hd0, hL, hb, hb1, hR₀, hinner, hfix, _⟩ :=
    aahZ B
  let ρ : ℝ := ‖(L : cZ →L[ℝ] cZ)‖ * b + 1
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hsize : ‖(L : cZ →L[ℝ] cZ)‖ * b ≤ ρ := by
    dsimp only [ρ]
    linarith
  have ckR : ∀ x : cZ, ‖x‖ ≤ 5 / 4 →
      (e (B.map x)).down = 0 + L (b • x) := by
    intro x hx
    simpa only [zero_add] using hinner x hx
  let C := fr4 B e L 0 hb hρ hsize ckR
  let r : ℝ := bhX L * b
  have hr : 0 < r := mul_pos (c4d L) hb
  let R : ℝ := max R₀ ((3 / 2) * ρ) + r + 1
  have qKh : R₀ ≤ R := by
    dsimp only [R]
    nlinarith [le_max_left R₀ ((3 / 2) * ρ)]
  have hρR : (3 / 2) * ρ ≤ R := by
    dsimp only [R]
    nlinarith [le_max_right R₀ ((3 / 2) * ρ)]
  have hrR : r < R := by
    dsimp only [R]
    nlinarith [le_max_left R₀ ((3 / 2) * ρ)]
  refine ⟨C, L, r, R, hr, hrR, ?_, ?_, ?_, ?_⟩
  · intro z t ht htop
    exact qFb B e L 0 hb hρ hsize ckR z ht htop
  · intro z t ht htop
    exact z8g B e L 0 hb hρ hsize ckR z ht htop
  · intro y hy
    have hrad : (3 / 2) * ρ ≤ ‖y.down - 0‖ := by
      simpa only [sub_zero] using hρR.trans hy
    simpa only [sub_zero] using
      z8h B e L 0 hb hρ hsize ckR y
        (hfix y (qKh.trans hy)) hrad
  · intro z s hs acH
    have aah0 : 0 < r / (1 - s) := div_pos hr (sub_pos.mpr hs.2)
    have hnorm : ‖(r / (1 - s)) • z.val‖ = r / (1 - s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos aah0,
        show ‖z.val‖ = 1 by simp, mul_one]
    have hef : e (ULift.up (0 + (r / (1 - s)) • z.val)) =
        ULift.up (0 + (r / (1 - s)) • z.val) := by
      apply hfix
      change R₀ ≤ ‖(0 : cZ) + (r / (1 - s)) • z.val‖
      rw [zero_add, hnorm]
      exact qKh.trans acH
    simpa only [zero_add] using
      z8j B e L 0 hb hρ hsize ckR z s hef hs
        (hρR.trans acH)
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
theorem aaht (i : Fin (F.event T hT).w6) :
    (efP F T hT i '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) ∩
        (F.event T hT).acuᶜ =
      efP F T hT i '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) := by
  ext y
  constructor
  · rintro ⟨⟨⟨z, s⟩, hs, rfl⟩, hy⟩
    have hpos : 0 < s := by
      by_contra h
      rcases lt_or_eq_of_le (le_of_not_gt h) with hneg | hzero
      · exact hy (interior_subset (aahf F T hT i
          ⟨(z, s), ⟨Set.mem_univ _, hs.2.1, hneg⟩, rfl⟩))
      · subst s
        have hf : efP F T hT i (z, 0) ∈
            frontier (F.event T hT).acu := by
          rw [(F.event T hT).bm0]
          apply Set.mem_iUnion.mpr
          refine ⟨i, ?_⟩
          rw [← qJX F T hT i]
          exact ⟨(z, 0), by simp, rfl⟩
        rw [(F.event T hT).bq8.isClosed.frontier_eq] at hf
        exact hy hf.1
    exact ⟨(z, s), ⟨Set.mem_univ _, hpos, hs.2.2⟩, rfl⟩
  · intro hy
    have hsub : (Set.univ : Set aZ) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
      fun z hz => ⟨hz.1, neg_one_lt_zero.trans hz.2.1, hz.2.2⟩
    refine ⟨Set.image_mono hsub hy, ?_⟩
    exact fun hret => Set.disjoint_left.mp
      (aahg F T hT i) hy hret
theorem aahu (i : Fin (F.event T hT).w6) :
    IsConnected (efP F T hT i '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)) := by
  let : ConnectedSpace aZ :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  apply (isConnected_univ.prod (isConnected_Ioo zero_lt_one)).image
  exact (aahd F T hT i).continuousOn.mono
    (fun z hz => ⟨hz.1, neg_one_lt_zero.trans hz.2.1, hz.2.2⟩)
theorem aahv :
    ∀ x ∈ closure (F.event T hT).acuᶜ,
      ∃ U : Set (F.slice (F.event T hT).kQ).carrier,
        IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ (F.event T hT).acuᶜ) := by
  let : LocallyConnectedSpace (F.slice (F.event T hT).kQ).carrier :=
    ChartedSpace.locallyConnectedSpace (Qc ℝ (Fin 3)) _
  intro x hx
  by_cases hxo : x ∈ (F.event T hT).acuᶜ
  · refine ⟨connectedComponentIn (F.event T hT).acuᶜ x,
      (F.event T hT).bq8.isClosed.isOpen_compl.connectedComponentIn,
      mem_connectedComponentIn hxo, ?_⟩
    rw [Set.inter_eq_left.mpr (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  · have hxr : x ∈ (F.event T hT).acu := by
      simpa only [Set.mem_compl_iff, not_not] using hxo
    have hxi : x ∉ interior (F.event T hT).acu := by
      simpa only [closure_compl, Set.mem_compl_iff] using hx
    have hf : x ∈ frontier (F.event T hT).acu := by
      rw [(F.event T hT).bq8.isClosed.frontier_eq]
      exact ⟨hxr, hxi⟩
    rw [(F.event T hT).bm0] at hf
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
    rw [← qJX F T hT i] at hi
    obtain ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩ := hi
    have hs0 : s = 0 := hs
    subst s
    refine ⟨efP F T hT i '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1),
      qJW F T hT i (isOpen_univ.prod isOpen_Ioo) Set.Subset.rfl,
      ⟨(z, 0), by simp, rfl⟩, ?_⟩
    rw [aaht]
    exact (aahu F T hT i).isPreconnected
theorem aaaH
    (x : (F.slice (F.event T hT).kQ).carrier)
    (hx : x ∈ (F.event T hT).acuᶜ) :
    closure (connectedComponentIn (F.event T hT).acuᶜ x) =
      connectedComponentIn (interior (F.event T hT).acu)ᶜ x := by
  simpa only [closure_compl] using
    aabG (aahv F T hT) x hx
theorem f46
    (x : (F.slice (F.event T hT).kQ).carrier) :
    Qg (closure (connectedComponentIn (F.event T hT).acuᶜ x)) := by
  let : CompactSpace (F.slice (F.event T hT).kQ).carrier :=
    isCompact_univ_iff.mp (F.aLV _
      (gPG F hT (F.event T hT).ayz
        (F.event T hT).ag9.le))
  exact isClosed_closure.isCompact
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qe M]
  [Qh (Qc ℝ (Fin 3)) M]
  [Qn (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
  {g₀ : k5} {K : agd}
  {I : aPV K g} (R : aCQ g₀ I)
theorem aacC {U : Set R.output.carrier}
    (hU : IsOpen U)
    (hsub : U ⊆ R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) :
    IsOpen (R.bm5 '' U) := by
  have hleft : Set.LeftInvOn R.collapse R.bm5
      (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) := by
    rintro y ⟨x, _, rfl⟩
    exact R.eUC ⟨x, rfl⟩
  have hinv : Qi (𝓡 3) (𝓡 3) ∞ R.collapse
      (R.bm5 '' (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1)) := by
    apply R.cCe.mono
    rintro x ⟨y, hy, rfl⟩
    exact mAX R hy
  exact iKK (qHC R)
    R.eb3 hinv hleft hU hsub
noncomputable def cwe (r c : ℝ) : e8 → M :=
  R.bm5 ∘ R.at6 ∘ bM8 r c
noncomputable def kaQ (r c : ℝ) : M → e8 :=
  eZG r c ∘ R.ddi ∘ R.collapse
variable {r c : ℝ} (hc : 0 < c) (hcr : c < r)
  (hdom : {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} ⊆
    g₀.metric.ball 0 (g₀.s9.radius + 5) ∩
      R.at6 ⁻¹' (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1))
include hc hcr hdom
theorem qHG {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    cwe R r c z ∈ I.b9.region (-I.b9.epsilon⁻¹) 1 :=
  mAX R (hdom (dXc hc hcr hz)).2
theorem kaR {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    R.collapse (cwe R r c z) = R.at6 (bM8 r c z) := by
  apply R.eUC
  obtain ⟨x, _, hx⟩ := (hdom (dXc hc hcr hz)).2
  exact ⟨x, hx⟩
theorem qHH {z : e8}
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    R.ddi (R.collapse (cwe R r c z)) = bM8 r c z := by
  rw [kaR R hc hcr hdom hz]
  exact R.dqo (hdom (dXc hc hcr hz)).1
theorem aacD :
    Qi ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (cwe R r c)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  apply R.eb3.comp
    (R.c2I.comp (qGj r c).contMDiffOn ?_) ?_
  · exact fun z hz => (hdom (dXc hc hcr hz)).1
  · exact fun z hz => (hdom (dXc hc hcr hz)).2
theorem aacE :
    Set.LeftInvOn (kaQ R r c) (cwe R r c)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) := by
  intro z hz
  change eZG r c (R.ddi (R.collapse (cwe R r c z))) = z
  rw [qHH R hc hcr hdom hz]
  exact qGl hc hcr hz
theorem aacF :
    Qi (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (kaQ R r c)
      (cwe R r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  have hsource : cwe R r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) ⊆
      I.b9.region (-I.b9.epsilon⁻¹) 1 := by
    rintro x ⟨z, hz, rfl⟩
    exact qHG R hc hcr hdom hz
  have hcap : Set.MapsTo R.collapse
      (cwe R r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
      (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 5)) := by
    rintro x ⟨z, hz, rfl⟩
    rw [kaR R hc hcr hdom hz]
    exact Set.mem_image_of_mem R.at6 (hdom (dXc hc hcr hz)).1
  apply (qGk r c).comp
    (R.cHO.comp (R.cCe.mono hsource) hcap)
  rintro x ⟨z, hz, rfl⟩
  change R.ddi (R.collapse (cwe R r c z)) ≠ 0
  rw [qHH R hc hcr hdom hz]
  apply norm_pos_iff.mp
  have h := dXc hc hcr hz
  linarith [h.1]
theorem aacG :
    IsOpen (cwe R r c '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)) := by
  have hopen : IsOpen {x : cZ | r - c < ‖x‖ ∧ ‖x‖ < r + c} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  change IsOpen ((R.bm5 ∘ R.at6 ∘ bM8 r c) '' _)
  rw [Set.image_comp, Set.image_comp, mAs hc hcr]
  apply aacC R
    (mAY R hopen (fun x hx => (hdom hx).1))
  rintro y ⟨x, hx, rfl⟩
  exact (hdom hx).2
theorem mAZ {z : aZ} {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r)
    (hclosed : Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    cwe R r c (z, s) ∈ I.b9.region (-I.b9.epsilon⁻¹) 0 := by
  have hz : (z, s) ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    ⟨Set.mem_univ _, hs.1, hs.2.trans zero_lt_one⟩
  apply (aacB R (hc.trans hcr) hball hclosed
    (hdom (dXc hc hcr hz)).1 ?_).1
  rw [Metric.mem_closedBall, dist_zero_right, mAr hc hcr hz]
  have hcs : c * s < 0 := mul_neg_of_pos_of_neg hc hs.2
  linarith
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (beta theta : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
  {k : ℝ} (hk : 0 < k)
noncomputable def aajy :
    Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun z := (theta z.1, k * z.2)
  invFun z := (theta.symm z.1, z.2 / k)
  left_inv z := Prod.ext (theta.symm_apply_apply z.1) (mul_div_cancel_left₀ z.2 hk.ne')
  right_inv z := Prod.ext (theta.apply_symm_apply z.1) (mul_div_cancel₀ z.2 hk.ne')
  contMDiff_toFun := (theta.contMDiff.comp contMDiff_fst).prodMk
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
  contMDiff_invFun := (theta.symm.contMDiff.comp contMDiff_fst).prodMk
    ((contDiff_id.div_const k).contMDiff.comp contMDiff_snd)
noncomputable def mCt (a : ℝ) (oT : 2 * (k * a) ≤ 1) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (bwE.{u} beta).carrier ∞ :=
  (aajy theta hk).toPartialDiffeomorph.trans
    (mBV beta (k * a) oT)
theorem aajz (a : ℝ) (oT : 2 * (k * a) ≤ 1) :
    (mCt.{u} beta theta hk a oT).source =
      Set.univ ×ˢ Set.Ioo (-a) a := by
  change Set.univ ∩ (fun z : e8 => (theta z.1, k * z.2)) ⁻¹'
    (Set.univ ×ˢ Set.Ioo (-(k * a)) (k * a)) = _
  ext z
  simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage,
    Set.mem_prod, Set.mem_Ioo]
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor <;> nlinarith
  · rintro ⟨hlo, hhi⟩
    constructor
    · nlinarith [mul_lt_mul_of_pos_left hlo hk]
    · exact mul_lt_mul_of_pos_left hhi hk
theorem aajA (a : ℝ) (oT : 2 * (k * a) ≤ 1) :
    brF (mCt.{u} beta theta hk a oT) =
      cUS beta := by
  rw [← qJG beta (k * a) oT]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(theta z.1, 0), ⟨Set.mem_univ _, rfl⟩, ?_⟩
    have hz0 : z.2 = 0 := hz.2
    change cUT beta (theta z.1, 0) =
      cUT beta (theta z.1, k * z.2)
    rw [hz0, mul_zero]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(theta.symm z.1, 0), ⟨Set.mem_univ _, rfl⟩, ?_⟩
    have hz0 : z.2 = 0 := hz.2
    change cUT beta (theta (theta.symm z.1), k * 0) =
      cUT beta z
    rw [mul_zero, theta.apply_symm_apply]
    exact congrArg (cUT beta) (Prod.ext rfl hz0.symm)
omit theta hk in
theorem aajB (z : aZ) (t : ℝ) :
    cUT.{u} beta (z, 1 + t) =
      cUT beta (beta z, t) := by
  apply ULift.ext
  have h := (kby beta (-1)
    (ccN (z, 1 + t))).symm
  simpa only [cUT, bUG, qKO,
    neg_neg, zpow_one, Int.cast_neg, Int.cast_one, Diffeomorph.coe_toEquiv,
    show (1 + t) + -1 = t by ring] using h
noncomputable def iLB
    (bP7 azj g : Qj (𝓡 2) (𝓡 2) aZ aZ ∞) :
    Qj (𝓡 2) (𝓡 2) aZ aZ ∞ :=
  bP7.symm.trans (g.trans azj)
theorem aajC
    (bP7 azj g : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
    (z : aZ) :
    iLB bP7 azj g (bP7 z) = azj (g z) := by
  change azj (g (bP7.symm (bP7 z))) = _
  rw [bP7.symm_apply_apply]
theorem aajD
    (bP7 azj g : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
    (z : aZ) (t : ℝ) :
    cUT.{u} (iLB bP7 azj g) (bP7 z, 1 + t) =
      cUT (iLB bP7 azj g) (azj (g z), t) := by
  rw [aajB, aajC]
end PoincareMT.M38
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
variable {Q : Type*} [Qe Q]
  [Qh (Qc ℝ (Fin 3)) Q]
variable (C : bhy Q)
theorem mBe :
    Set.range (fun z : aZ => C.collar (z, 0)) = C.sphere := by
  rw [← C.c1S]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(z, 0), by simp, rfl⟩
  · rintro y ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
    have hs0 : s = 0 := hs
    subst s
    exact Set.mem_range_self z
theorem mBm :
    C.sphere ⊆ closure C.ayh ∩ closure C.aGn := by
  intro y hy
  rw [← mBe C] at hy
  obtain ⟨z, rfl⟩ := hy
  have kH {a b : ℝ} (hab : a < b) (ha : -1 < a) (hb : b < 1)
      (hzero : a ≤ 0 ∧ 0 ≤ b) {U : Set Q}
      (hsub : C.collar '' (Set.univ ×ˢ Set.Ioo a b) ⊆ U) :
      C.collar (z, 0) ∈ closure U := by
    let V : Set e8 := Set.univ ×ˢ Set.Ioo a b
    have hclosure : closure V = Set.univ ×ˢ Set.Icc a b := by
      dsimp only [V]
      rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
    have hdom : closure V ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
      rw [hclosure]
      intro p hp
      exact ⟨hp.1, ha.trans_le hp.2.1, hp.2.2.trans_lt hb⟩
    have hmem : (z, 0) ∈ closure V := by
      rw [hclosure]
      exact ⟨Set.mem_univ z, hzero⟩
    apply closure_mono hsub
    exact (C.dSY.contMDiffOn.continuousOn.mono hdom).image_closure
      (Set.mem_image_of_mem _ hmem)
  constructor
  · apply kH (a := -(1 / 2)) (b := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    apply Set.Subset.trans (Set.image_mono ?_) C.dSZ
    intro p hp
    exact ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  · apply kH (a := 0) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    apply Set.Subset.trans (Set.image_mono ?_) C.do5
    intro p hp
    exact ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
theorem ka5 :
    C.ayh ∪ C.sphere = C.aGnᶜ ∧
      C.aGn ∪ C.sphere = C.ayhᶜ := by
  have hcover (y : Q) : y ∈ C.ayh ∪ C.aGn ∪ C.sphere := by
    rw [C.cover]
    exact Set.mem_univ y
  constructor
  · ext y
    constructor
    · rintro (hy | hy) kJ
      · exact Set.disjoint_left.mp C.disjoint hy kJ
      · exact Set.disjoint_left.mp C.bTw hy (Or.inr kJ)
    · intro hy
      rcases hcover y with (fO | kJ) | aaW
      · exact Or.inl fO
      · exact (hy kJ).elim
      · exact Or.inr aaW
  · ext y
    constructor
    · rintro (hy | hy) fO
      · exact Set.disjoint_left.mp C.disjoint fO hy
      · exact Set.disjoint_left.mp C.bTw hy (Or.inl fO)
    · intro hy
      rcases hcover y with (fO | kJ) | aaW
      · exact (hy fO).elim
      · exact Or.inl kJ
      · exact Or.inr aaW
theorem gQc :
    closure C.ayh = C.ayh ∪ C.sphere ∧
      closure C.aGn = C.aGn ∪ C.sphere := by
  constructor
  · have hclosed : IsClosed (C.ayh ∪ C.sphere) := by
      rw [(ka5 C).1]
      exact C.bAM.isClosed_compl
    apply (closure_minimal Set.subset_union_left hclosed).antisymm
    rintro y (hy | hy)
    · exact subset_closure hy
    · exact (mBm C hy).1
  · have hclosed : IsClosed (C.aGn ∪ C.sphere) := by
      rw [(ka5 C).2]
      exact C.bC6.isClosed_compl
    apply (closure_minimal Set.subset_union_left hclosed).antisymm
    rintro y (hy | hy)
    · exact subset_closure hy
    · exact (mBm C hy).2
theorem aaeL :
    frontier C.ayh = C.sphere ∧ frontier C.aGn = C.sphere := by
  constructor
  · rw [frontier, C.bC6.interior_eq, (gQc C).1]
    ext y
    constructor
    · rintro ⟨hy | hy, hnot⟩
      · exact (hnot hy).elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, fun fO =>
        Set.disjoint_left.mp C.bTw hy (Or.inl fO)⟩
  · rw [frontier, C.bAM.interior_eq, (gQc C).2]
    ext y
    constructor
    · rintro ⟨hy | hy, hnot⟩
      · exact (hnot hy).elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, fun kJ =>
        Set.disjoint_left.mp C.bTw hy (Or.inr kJ)⟩
theorem aaeJ :
    Qg (closure C.ayh) ∧ Qg (closure C.aGn) := by
  let : CompactSpace Q := isCompact_univ_iff.mp C.compact
  exact ⟨isClosed_closure.isCompact, isClosed_closure.isCompact⟩
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
private instance cDL :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
theorem bJX :
    IsLocalHomeomorph (Quotient.mk' : vG → akp) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  let V : Set vG := {x | 0 < inner ℝ a.val x.val}
  have hopen : IsOpen V :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have ha : a ∈ V := by
    change 0 < inner ℝ a.val a.val
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a]
    norm_num
  refine ⟨V, hopen.mem_nhds ha, ?_⟩
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtype_val) ?_
    (iLn.isOpenMap.domRestrict hopen)
  intro x y hxy
  have aiS : x.1 = y.1 ∨ x.1 = -y.1 := Quotient.exact hxy
  rcases aiS with h | h
  · exact Subtype.ext h
  · have hx : 0 < inner ℝ a.val x.1.val := x.2
    have hy : 0 < inner ℝ a.val y.1.val := y.2
    rw [h] at hx
    change 0 < inner ℝ a.val (-y.1.val) at hx
    rw [inner_neg_right] at hx
    linarith
theorem aaeB {g : vG → vG}
    {W : Set vG} (hW : IsOpen W) (hg : Ql g W)
    (aiS : ∀ x ∈ W, (Quotient.mk' (g x) : akp) = Quotient.mk' x)
    {x : vG} (hx : x ∈ W) :
    g =ᶠ[𝓝 x] id ∨ g =ᶠ[𝓝 x] Neg.neg := by
  have hcont : ContinuousAt g x := (hg x hx).continuousAt (hW.mem_nhds hx)
  rcases (Quotient.exact (aiS x hx) : g x = x ∨ g x = -x) with h | h
  · left
    have hn : g x ≠ -x := by
      rw [h]
      exact (mBc x).symm
    filter_upwards [hW.mem_nhds hx,
      (hcont.ne_iff_eventually_ne continuous_neg.continuousAt).mp hn] with y hy hne
    exact (Quotient.exact (aiS y hy) : g y = y ∨ g y = -y).resolve_right hne
  · right
    have hn : g x ≠ x := by
      rw [h]
      exact mBc x
    filter_upwards [hW.mem_nhds hx,
      (hcont.ne_iff_eventually_ne continuous_id.continuousAt).mp hn] with y hy hne
    exact (Quotient.exact (aiS y hy) : g y = y ∨ g y = -y).resolve_left hne
theorem aaeC {g : vG → vG}
    {W : Set vG} (hW : IsOpen W) (hg : Ql g W)
    (aiS : ∀ x ∈ W, (Quotient.mk' (g x) : akp) = Quotient.mk' x) :
    Qi (𝓡 3) (𝓡 3) ∞ g W := by
  intro x hx
  rcases aaeB hW hg aiS hx with h | h
  · exact (contMDiffAt_id.congr_of_eventuallyEq h).contMDiffWithinAt
  · exact ((contMDiff_neg_sphere (n := 3) (m := ∞) x).congr_of_eventuallyEq h).contMDiffWithinAt
theorem mBl (a : vG) :
    Qi (𝓡 3) (𝓡 3) ∞
      (bJX.localInverseAt a ∘
        (Quotient.mk' : vG → akp))
      ((Quotient.mk' : vG → akp) ⁻¹'
        (bJX.localInverseAt a).source) := by
  let e := bJX.localInverseAt a
  apply aaeC
    (e.open_source.preimage continuous_quotient_mk')
    (e.continuousOn.comp continuous_quotient_mk'.continuousOn (fun _ hx => hx))
  intro x hx
  exact bJX.apply_localInverseAt_of_mem hx
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem mA5 (Q : l5)
    [CompactSpace Q.carrier] (B : aYj Q) :
    let A := c4g Q B.projection B.a12
    ∃ D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        e8 A.carrier ∞,
      ∀ p, fr8 Q B.projection B.a12 (D p) = p.2 := by
  let A := c4g Q B.projection B.a12
  let q := dsK Q B.projection B.a12
  let h := fr8 Q B.projection B.a12
  have hq := gPO Q B.projection B.a12
  have hh := mAf Q B.projection B.a12
  obtain ⟨U, hU, hbU, f, g, himage, hleft, hright, hf, hg, r8⟩ :=
    B.dTl (asV 0)
  have hginv (p : aZ × auS) (hp : p ∈ univ ×ˢ U) :
      B.projection (g p) = p.2 := by
    obtain ⟨y, hy, hfy⟩ := himage.symm ▸ hp
    rw [← hfy, hleft hy, r8 y hy]
  let S : aZ → A.carrier := fun z =>
    ⟨(g (z, asV 0), 0), hginv _ ⟨mem_univ _, hbU⟩⟩
  have fsj (z : aZ) : h (S z) = 0 := rfl
  have qHY : ContMDiff (𝓡 2) (𝓡 3) ∞
      (fun z : aZ => g (z, asV 0)) := by
    apply contMDiffOn_univ.mp
    exact hg.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun _ _ => ⟨mem_univ _, hbU⟩)
  have fH0 : Continuous S :=
    (qHY.continuous.prodMk continuous_const).subtype_mk _
  have hS : ContMDiff (𝓡 2) (𝓡 3) ∞ S :=
    z9z (𝓡 2) q hq S fH0 qHY
  let R : A.carrier → aZ := fun a => (f (q a)).1
  have hRS (z : aZ) : R (S z) = z :=
    congrArg Prod.fst (hright (show (z, asV 0) ∈ univ ×ˢ U from
      ⟨mem_univ _, hbU⟩))
  have oW (a : A.carrier) (ha : h a = 0) : B.projection (q a) = asV 0 := by
    have he : B.projection (q a) = asV (h a) :=
      a03.eA7 B.projection a
    rwa [ha] at he
  have hSR (a : A.carrier) (ha : h a = 0) : S (R a) = a := by
    have hau : q a ∈ B.projection ⁻¹' U := by
      change B.projection (q a) ∈ U
      rw [oW a ha]
      exact hbU
    have he : ((f (q a)).1, asV 0) = f (q a) :=
      Prod.ext rfl ((oW a ha).symm.trans (r8 (q a) hau).symm)
    apply Subtype.ext
    apply Prod.ext
    · change g ((f (q a)).1, asV 0) = q a
      rw [he, hleft hau]
    · exact ha.symm
  obtain ⟨Φ, hi, hadd, hΦ, lB⟩ := aadc Q B
  change ∀ t a, h (Φ t a) = h a + t at lB
  let Z : A.carrier → A.carrier := fun a => Φ (-h a) a
  have hZ : ContMDiff (𝓡 3) (𝓡 3) ∞ Z :=
    hΦ.comp (hh.neg.prodMk contMDiff_id)
  have eKY (a : A.carrier) : h (Z a) = 0 := by
    change h (Φ (-h a) a) = 0
    rw [lB]
    exact add_neg_cancel _
  have hRZ : ContMDiff (𝓡 3) (𝓡 2) ∞ (R ∘ Z) := by
    have hs : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞
        (fun a => f (q (Z a))) := by
      apply contMDiffOn_univ.mp
      apply hf.comp (hq.contMDiff.comp hZ).contMDiffOn
      intro a _
      change B.projection (q (Z a)) ∈ U
      rw [oW (Z a) (eKY a)]
      exact hbU
    exact hs.fst
  let D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 A.carrier ∞ := {
    toEquiv := {
      toFun := fun p => Φ p.2 (S p.1)
      invFun := fun a => (R (Z a), h a)
      left_inv := by
        intro p
        have hc : h (Φ p.2 (S p.1)) = p.2 := by
          rw [lB, fsj, zero_add]
        have hz : Z (Φ p.2 (S p.1)) = S p.1 := by
          change Φ (-h (Φ p.2 (S p.1))) (Φ p.2 (S p.1)) = S p.1
          rw [hc, ← hadd, neg_add_cancel, hi]
        exact Prod.ext (by change R (Z (Φ p.2 (S p.1))) = p.1; rw [hz, hRS]) hc
      right_inv := by
        intro a
        change Φ (h a) (S (R (Z a))) = a
        rw [hSR (Z a) (eKY a)]
        change Φ (h a) (Φ (-h a) a) = a
        rw [← hadd, add_neg_cancel, hi] }
    contMDiff_toFun := hΦ.comp (contMDiff_snd.prodMk (hS.comp contMDiff_fst))
    contMDiff_invFun := hRZ.prodMk hh }
  refine ⟨D, fun p => ?_⟩
  change h (Φ p.2 (S p.1)) = p.2
  rw [lB, fsj, zero_add]
end PoincareMT.M38
end
section
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (B₀ B₁ : ahm aqG.{u})
  (H : @ae2 (aqG.{u}).carrier
    (aqG.{u}).topologicalSpace (aqG.{u}).chartedSpace
    (B₀.closedBall ∪ B₁.closedBall)ᶜ)
  (beta : Qj (𝓡 2) (𝓡 2) aZ aZ ∞)
noncomputable def cDP :
    ak4 aqG.{u} (bwE.{u} beta)
      (B₀.closedBall ∪ B₁.closedBall)ᶜ (cUS beta)ᶜ :=
  @aadd.{u} beta aqG.{u}
    (B₀.closedBall ∪ B₁.closedBall)ᶜ H
theorem qHZ (x : aqG.{u}.carrier) :
    (cDP B₀ B₁ H beta).map x =
      cUT beta (H.inverse x) := rfl
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qe M] [MeasurableSpace M] [BorelSpace M]
  [Qh (Qc ℝ (Fin 3)) M]
  [Qn (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
theorem z4D (I : bf9 N)
    (L : bGE I) : L.c3H.Nonempty := by
  refine ⟨I.b2J.bWV, ?_⟩
  change I.b2J.bWV ∈ (↑L.c3H : Set ℝ)
  rw [L.eX7]
  exact ⟨I.b2J.ljW,
    I.global.certificate.flow.ao7 I.b2J.ljU, le_rfl⟩
theorem z4i (I : bf9 N)
    (L : bGE I) :
    ∃ e : bpg I L, ∀ e' : bpg I L, e.1 ≤ e'.1 := by
  let hnonempty := z4D I L
  refine ⟨⟨L.c3H.min' hnonempty, L.c3H.min'_mem hnonempty⟩, ?_⟩
  intro e'
  exact L.c3H.min'_le e'.1 e'.2
noncomputable def z4E (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (fO : ∀ e' : bpg I L, e.1 ≤ e'.1) :
    Qj (𝓡 3) (𝓡 3)
      (I.global.certificate.flow.slice (a13 I L e).blz).carrier
      (I.global.certificate.flow.slice 0).carrier ∞ := by
  have hpred := z4F I L e fO
  rw [← hpred]
  exact (a13 I L e).iGC.symm
noncomputable def z4l (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (fO : ∀ e' : bpg I L, e.1 ≤ e'.1)
    (R : c4a (f4C I L e)
      (I.global.certificate.flow.slice (a13 I L e).blz)) :
    c4a (iKa I L) (I.global.certificate.flow.slice 0) :=
  (R.reindex (qC8 I L e fO)
    (z4C I L e fO)).cUj
      (z4E I L e fO)
theorem z4m (I : bf9 N) :
    IsConnected (Set.univ : Set (I.global.certificate.flow.slice 0).carrier) := by
  have himage := I.icC.image I.global.certificate.cH0
    I.global.certificate.cH0.continuous.continuousOn
  rw [Set.image_univ] at himage
  have hrange : Set.range (I.global.certificate.cH0 : M → _) = Set.univ :=
    I.global.certificate.cH0.surjective.range_eq
  rwa [hrange] at himage
end PoincareMT
end
section
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT
noncomputable def a8b.substitute
    {A B : l5.{u}} {ι : Type v}
    {pieces : ι → l5.{u}}
    (S : a8b A B) (R : c4a pieces B)
    (aiE : ∀ i, Nonempty (pieces i).carrier) :
    c4a
      (Sum.elim pieces
        (fun j : {i : Fin S.a4D // S.kind i ≠ .awG} => S.piece j.val)) A := by
  classical
  let Q := S.z4q
  let p := fun j : Fin R.count => pieces (R.index j)
  let q := fun j : Fin Q.count => S.piece (Q.index j).val
  have hq : ∀ j, Nonempty (q j).carrier := fun j =>
    ⟨(S.dGD (Q.index j).val).nonempty.choose⟩
  let D : aAF q S.frR := Q.assembly.disjoint_union
  let T : aAG (Fin.append p q)
      (B.sum S.frR) := {
    initial := R.assembly.initial.sum S.frR
    disjoint_union := R.assembly.disjoint_union.append D
      (fun j => aiE (R.index j)) hq
    operations := bhQ.z4G S.frR
      R.assembly.operations }
  let e := finSumFinEquiv.symm.trans (Equiv.sumCongr R.index Q.index)
  refine ⟨R.count + Q.count, e, ?_⟩
  apply (T.z4H S.z4u S.reconstruction.operations).j9r
    (Equiv.refl _)
  intro j
  cases j using Fin.addCases with
  | left j => simp [e, p, Fin.append_left]
  | right j => simp [e, q, Fin.append_right]
end PoincareMT
end
section
open Set
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qn (𝓡 2) ∞ M]
  (D : afO (M := M))
theorem adJ5
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    {a b : D.vertices × (Bool × Bool)} (hab : a ≠ b) :
    aqX ((B a.1).coordinates a.2) ((B b.1).coordinates b.2)
      (afS (B a.1).iO) (afS (B b.1).iO) := by
  classical
  rcases a with ⟨p, s⟩
  rcases b with ⟨q, t⟩
  by_cases hpq : p = q
  · subst q
    have hst : s ≠ t := fun h => hab (Prod.ext rfl h)
    rcases (B p).adMF hst with ⟨k, hk, aap⟩ | hpoint
    · apply aqX.dAT k k 0 1 0 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · simpa only [uIcc_of_le zero_le_one, (B p).aCZ, (B p).amf] using hk
      · simpa only [uIcc_of_le zero_le_one, (B p).aCZ, (B p).amf] using
          hk.trans aap
    · apply aqX.point (p : M)
      · rw [← (B p).c0p s]
        exact (B p).r3h s
      · rw [← (B p).c0p t]
        exact (B p).r3h t
      · rw [← (B p).aCZ s, ← (B p).aCZ t, hpoint]
  · apply aqX.disjoint
    rw [← (B p).aCZ s, ← (B q).aCZ t]
    exact (hdisjoint p q hpq).mono ((B p).d1r s) ((B q).d1r t)
end PoincareMT.Topology.Surface.afO
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qn (𝓡 2) ∞ M]
variable (D : afO (M := M))
namespace aGE
variable {D} {e : D.ajr} {R : D.regions}
  {C : Qa (Qc ℝ (Fin 2)) M} {a b : ℝ}
  (S : D.aGE e R C a b)
def c8s (i : Fin S.count) : Set M :=
  (D.edge e.1 e.2).map '' Icc (S.cut i.castSucc) (S.cut i.succ)
omit [T2Space M]
theorem adOP (i : Fin S.count) :
    S.c8s i ⊆ (D.edge e.1 e.2).map '' Icc a b :=
  image_mono (S.jlz i)
theorem nxU (i : Fin S.count) :
    S.c8s i ⊆ (D.edge e.1 e.2).map '' Ioo (0 : ℝ) 1 :=
  image_mono (S.eJM i)
theorem n44 :
    (⋃ i, S.c8s i) = (D.edge e.1 e.2).map '' Icc a b := by
  simp only [c8s, ← image_iUnion]
  rw [jk5 S.count_pos S.cut S.aof.monotone,
    S.aJ7, S.aId]
theorem r4h {i j : Fin S.count}
    (o8 : (i : ℕ) + 1 < (j : ℕ)) :
    Disjoint (S.c8s i) (S.c8s j) := by
  have hlt : S.cut i.succ < S.cut j.castSucc := S.aof o8
  apply disjoint_left.mpr
  rintro q ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
  have htu : u = t := D.bzX e.1 e.2
    (Ioo_subset_Icc_self (S.eJM j hu))
    (Ioo_subset_Icc_self (S.eJM i ht)) heq
  subst u
  exact (not_lt_of_ge (hu.1.trans ht.2)) hlt
end aGE
omit [T2Space M] in
theorem adOQ
    (chart : D.regions → D.centers) (cut : D.ajr → Bool → ℝ)
    (S : ∀ p : D.aoB,
      D.aGE p.1.2 p.1.1
        (chartAt (Qc ℝ (Fin 2)) (chart p.1.1 : M)).symm
        (cut p.1.2 false) (1 - cut p.1.2 true))
    (p : D.aoB) :
    (⋃ i, (S p).c8s i) = D.ele cut p.1.2 :=
  (S p).n44
omit [T2Space M] in
theorem r4i
    (chart : D.regions → D.centers) {cut : D.ajr → Bool → ℝ}
    (j8 : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3))
    (S : ∀ p : D.aoB,
      D.aGE p.1.2 p.1.1
        (chartAt (Qc ℝ (Fin 2)) (chart p.1.1 : M)).symm
        (cut p.1.2 false) (1 - cut p.1.2 true))
    {p q : D.aoB} (hpq : p.1.2 ≠ q.1.2)
    (i : Fin (S p).count) (j : Fin (S q).count) :
    Disjoint ((S p).c8s i) ((S q).c8s j) :=
  (D.adN0 j8 hpq).mono ((S p).adOP i)
    (((S q).nxU j).trans (image_mono Ioo_subset_Icc_self))
end afO
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qn (𝓡 2) ∞ M]
variable {D : afO (M := M)}
  {e : D.ajr} {R : D.regions}
  {C : Qa (Qc ℝ (Fin 2)) M} {a b : ℝ}
namespace aE6
variable (P : D.aE6 e R C a b)
omit [T2Space M] in
theorem nxR (hab : a ≤ b) :
    P.parameter a ∈ Ioo P.d1t P.d1u ∧
      P.parameter b ∈ Ioo P.d1t P.d1u := by
  have hab' := P.kQx.monotoneOn
    (P.bEW (left_mem_Icc.mpr hab))
    (P.bEW (right_mem_Icc.mpr hab)) hab
  exact ⟨⟨P.iG_left_lt, hab'.trans_lt P.iG_right_lt⟩,
    ⟨P.iG_left_lt.trans_le hab', P.iG_right_lt⟩⟩
end aE6
namespace aGE
variable (S : D.aGE e R C a b)
def asn : Fin S.count := ⟨0, S.count_pos⟩
def asR : Fin S.count := ⟨S.count - 1, Nat.sub_lt S.count_pos (by decide)⟩
omit [T2Space M] in
@[simp] theorem ceY : S.asn.castSucc = 0 := rfl
omit [T2Space M] in
@[simp] theorem b9r : S.asR.succ = Fin.last S.count := by
  apply Fin.ext
  change S.count - 1 + 1 = S.count
  have := S.count_pos
  omega
structure aPD (aWZ aVw : Qc ℝ (Fin 2)) where
  direction : Fin (S.count + 1) → Qc ℝ (Fin 2)
  separator : ∀ i j : Fin S.count, i.succ = j.castSucc → Qc ℝ (Fin 2) →L[ℝ] ℝ
  first : direction 0 = aWZ
  last : direction (Fin.last S.count) = aVw
  fF0 : ∀ k, direction k ≠ 0
  jmu : ∀ i, 0 < ((S.piece i).frame (direction i.castSucc)).2 -
    deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.castSucc)) *
      ((S.piece i).frame (direction i.castSucc)).1
  nxS : ∀ i, 0 < ((S.piece i).frame (direction i.succ)).2 -
    deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.succ)) *
      ((S.piece i).frame (direction i.succ)).1
  n66 : ∀ (i j : Fin S.count) (_hij : i.succ = j.castSucc),
    direction i.succ = (S.piece i).frame.symm (0, 1)
  kR8 : ∀ (i j : Fin S.count) (hij : i.succ = j.castSucc), separator i j hij (direction i.succ) = 0
  kR9 : ∀ (i j : Fin S.count) (hij : i.succ = j.castSucc),
    0 < separator i j hij ((S.piece i).frame.symm
      (1, deriv (S.piece i).lower ((S.piece i).parameter (S.cut i.succ))))
  kSa : ∀ (i j : Fin S.count) (hij : i.succ = j.castSucc),
    0 < separator i j hij ((S.piece j).frame.symm
      (1, deriv (S.piece j).lower ((S.piece j).parameter (S.cut i.succ))))
  adOF : ∀ (i j : Fin S.count) (_hij : i.succ = j.castSucc), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • direction i.succ ∈ C.source ∧
    C (C.symm ((D.edge e.1 e.2).map (S.cut i.succ)) + r • direction i.succ) ∈
      connectedComponentIn (acU D.centers D.radius)ᶜ R
omit [T2Space M] in
theorem adOG
    (aHi : Qi (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (aWZ aVw : Qc ℝ (Fin 2))
    (clh : 0 < ((S.piece S.asn).frame aWZ).2 -
      deriv (S.piece S.asn).lower ((S.piece S.asn).parameter a) *
        ((S.piece S.asn).frame aWZ).1)
    (b9X : 0 < ((S.piece S.asR).frame aVw).2 -
      deriv (S.piece S.asR).lower ((S.piece S.asR).parameter b) *
        ((S.piece S.asR).frame aVw).1) :
    Nonempty (S.aPD aWZ aVw) := by
  rcases S with ⟨n, hn, c, hc, fO, hlast, hmem, piece⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have adOH : 0 < ((piece 0).frame aWZ).2 -
      deriv (piece 0).lower ((piece 0).parameter (c 0)) * ((piece 0).frame aWZ).1 := by
    change 0 < ((piece 0).frame aWZ).2 -
      deriv (piece 0).lower ((piece 0).parameter a) * ((piece 0).frame aWZ).1 at clh
    have he := congrArg (fun t => deriv (piece 0).lower ((piece 0).parameter t)) fO
    rw [he]
    exact clh
  have adOI : 0 < ((piece (Fin.last m)).frame aVw).2 -
      deriv (piece (Fin.last m)).lower ((piece (Fin.last m)).parameter (c (Fin.last (m + 1)))) *
        ((piece (Fin.last m)).frame aVw).1 := by
    change 0 < ((piece (Fin.last m)).frame aVw).2 -
      deriv (piece (Fin.last m)).lower ((piece (Fin.last m)).parameter b) *
        ((piece (Fin.last m)).frame aVw).1 at b9X
    have he := congrArg (fun t => deriv (piece (Fin.last m)).lower
      ((piece (Fin.last m)).parameter t)) hlast
    rw [he]
    exact b9X
  obtain ⟨d, ℓ, hd0, adOJ, b5n, akF, hsep⟩ :=
    D.adN2 e R C aHi c hc
      (fun i => (piece i).frame) (fun i => (piece i).parameter) (fun i => (piece i).lower)
      (fun i => (piece i).jlc) (fun i => (piece i).a9X)
      (fun i => (piece i).bEW) (fun i => (piece i).kQz)
      (fun i => (piece i).fFQ) (fun i => (piece i).r4b)
      (fun i => (piece i).d1t) (fun i => (piece i).d1u) (fun i => (piece i).fAn)
      (fun i => (piece i).iG_width_pos)
      (fun i => (piece i).nxR (hc Fin.castSucc_lt_succ).le)
      (fun i x hx z hz => ⟨((piece i).iG x hx z hz).1, ((piece i).iG x hx z hz).2.2.1⟩)
      aWZ aVw adOH adOI
  have fAo : ∀ i j : Fin (m + 1), i.succ = j.castSucc →
      ∃ l : Qc ℝ (Fin 2) →L[ℝ] ℝ,
        d i.succ = (piece i).frame.symm (0, 1) ∧ l (d i.succ) = 0 ∧
        0 < l ((piece i).frame.symm (1, deriv (piece i).lower ((piece i).parameter (c i.succ)))) ∧
        0 < l ((piece j).frame.symm (1, deriv (piece j).lower ((piece j).parameter (c i.succ)))) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          C.symm ((D.edge e.1 e.2).map (c i.succ)) + r • d i.succ ∈ C.source ∧
          C (C.symm ((D.edge e.1 e.2).map (c i.succ)) + r • d i.succ) ∈
            connectedComponentIn (acU D.centers D.radius)ᶜ R := by
    intro i j hij
    have hv : i.val + 1 = j.val := congrArg Fin.val hij
    have hi : i.val < m := by omega
    let k : Fin m := ⟨i.val, hi⟩
    have hik : i = k.castSucc := by apply Fin.ext; rfl
    have hjk : j = k.succ := by apply Fin.ext; exact hv.symm
    rw [hik, hjk]
    exact ⟨ℓ k, hsep k⟩
  choose separator frq using fAo
  refine ⟨{
    direction := d
    separator := separator
    first := hd0
    last := adOJ
    fF0 := b5n
    jmu := fun i => (akF i).1
    nxS := fun i => (akF i).2
    n66 := fun i j hij => (frq i j hij).1
    kR8 := fun i j hij => (frq i j hij).2.1
    kR9 := fun i j hij => (frq i j hij).2.2.1
    kSa := fun i j hij => (frq i j hij).2.2.2.1
    adOF := fun i j hij => (frq i j hij).2.2.2.2
  }⟩
end aGE
end PoincareMT.Topology.Surface.afO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO.aE6
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qn (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qa (Qc ℝ (Fin 2)) M} {a b : ℝ}
  (G : D.aE6 e R C a b)
variable {ua wa ub wb : ℝ}
  (P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb)
noncomputable def strip : Qa (ℝ × ℝ) M :=
  (P.aIh G.frame.symm G.parameter.open_target G.a9X).trans C
omit [T2Space M]
theorem nxT (q : ℝ × ℝ) :
    G.strip P q = C (G.frame.symm
      (P.A q.2 + q.1 * (P.B q.2 - P.A q.2),
        G.lower (P.A q.2 + q.1 * (P.B q.2 - P.A q.2)) + q.2)) := by
  change C (P.aIh G.frame.symm G.parameter.open_target G.a9X q) = _
  rw [P.eNA, P.a33]
  rfl
theorem jld (t : ℝ) :
    G.strip P (t, 0) = C (G.frame.symm
      (G.parameter a + t * (G.parameter b - G.parameter a),
        G.lower (G.parameter a + t * (G.parameter b - G.parameter a)))) := by
  change C (P.aIh G.frame.symm G.parameter.open_target G.a9X (t, 0)) = _
  rw [P.dAE]
theorem kQ2 (hab : a < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, (0 : ℝ)) ∈ (G.strip P).source := by
  refine ⟨P.d6L G.frame.symm G.parameter.open_target
    G.a9X (G.dyo hab) G.ghI ht, ?_⟩
  change P.aIh G.frame.symm G.parameter.open_target G.a9X (t, 0) ∈ C.source
  rw [P.dAE]
  apply G.kQz _ (G.ghI ?_)
  have h := G.dyo hab
  constructor <;> nlinarith [ht.1, ht.2]
theorem gps (hab : a < b) :
    (fun t => G.strip P (t, 0)) '' Icc (0 : ℝ) 1 =
      (D.edge e.1 e.2).map '' Icc a b := by
  let f : ℝ → ℝ := fun t => G.parameter a + t * (G.parameter b - G.parameter a)
  have hf : f '' Icc (0 : ℝ) 1 = Icc (G.parameter a) (G.parameter b) := by
    have he : f = AffineMap.lineMap (G.parameter a) (G.parameter b) := by
      funext t
      simp only [f, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    rw [he, ← segment_eq_image_lineMap, segment_eq_Icc (G.dyo hab).le]
  calc
    _ = (fun x => C (G.frame.symm (x, G.lower x))) '' (f '' Icc (0 : ℝ) 1) := by
      rw [image_image]
      exact image_congr (fun t _ => G.jld P t)
    _ = _ := by rw [hf, G.nxW]
theorem nxV (hab : a < b) :
    ∃ δ > 0, δ ≤ P.radius ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ z : ℝ, |z| < δ →
        (t, z) ∈ (G.strip P).source ∧
        (G.strip P (t, z) ∈ acU D.centers D.radius ↔ z = 0) ∧
        (G.strip P (t, z) ∈ connectedComponentIn
          (acU D.centers D.radius)ᶜ R ↔ 0 < z) ∧
        (0 ≤ z → G.strip P (t, z) ∈ closure (connectedComponentIn
          (acU D.centers D.radius)ᶜ R)) := by
  have hga := G.dyo hab
  have hA : ContinuousAt P.A 0 := P.dNT.continuousOn.continuousAt
    (isOpen_Ioo.mem_nhds ⟨by linarith [P.radius_pos], P.radius_pos⟩)
  have hB : ContinuousAt P.B 0 := P.dk6.continuousOn.continuousAt
    (isOpen_Ioo.mem_nhds ⟨by linarith [P.radius_pos], P.radius_pos⟩)
  have hleft : P.A 0 ∈ Ioo G.d1t G.d1u := by
    simpa only [P.A_zero, mem_Ioo] using And.intro G.iG_left_lt (hga.trans G.iG_right_lt)
  have hright : P.B 0 ∈ Ioo G.d1t G.d1u := by
    simpa only [P.cGR, mem_Ioo] using And.intro (G.iG_left_lt.trans hga) G.iG_right_lt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hA.preimage_mem_nhds (isOpen_Ioo.mem_nhds hleft))
      (hB.preimage_mem_nhds (isOpen_Ioo.mem_nhds hright)))
  obtain ⟨s, hs, hsource⟩ := fe0 (G.strip P)
    (fun _ ht => G.kQ2 P hab ht)
  let δ := min (min r s) (min G.fAn P.radius)
  have hδ : 0 < δ := lt_min (lt_min hr hs) (lt_min G.iG_width_pos P.radius_pos)
  have hδr : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hδs : δ ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hδG : δ ≤ G.fAn := (min_le_right _ _).trans (min_le_left _ _)
  have hδP : δ ≤ P.radius := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, hδP, fun t ht z hz => ?_⟩
  have habz := hball (show z ∈ Metric.ball (0 : ℝ) r by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hz.trans_le hδr)
  have hx : P.A z + t * (P.B z - P.A z) ∈ Ioo G.d1t G.d1u := by
    have hconv := (convex_Ioo G.d1t G.d1u).segment_subset habz.1 habz.2
      (lineMap_mem_segment ℝ (P.A z) (P.B z) ht)
    convert hconv using 1
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring
  have h := G.iG _ hx z (hz.trans_le hδG)
  exact ⟨hsource ⟨ht, abs_lt.mp (hz.trans_le hδs)⟩, by simpa only [G.nxT P] using h.2⟩
end PoincareMT.Topology.Surface.afO.aE6
end
section
open Set
open scoped ContDiff Topology Manifold
namespace PoincareMT.Topology.Surface
namespace aeO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M]
  {r : M → ℝ} {p : M} (P : aeO r p)
omit [T2Space M] in
theorem adQz {ε : ℝ} (oT : ε ≤ P.width)
    {i j : Bool × Bool} (hij : i ≠ j) {q : M} (hqp : q ≠ p)
    (hq : q ∈ P.a7B i ε) (hqj : q ∈ P.a3F j) :
    ∀ s, q ∈ P.a3F s → s = i ∨ s = j := by
  have hagree (s : Bool × Bool) (hs : q ∈ P.a3F s) : s.1 = i.1 := by
    by_contra h
    exact hqp (P.hq7 (Ne.symm h) oT ⟨hq, hs⟩)
  have hj := hagree j hqj
  have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext hj.symm h)
  intro s hs
  have hm : s.2 = i.2 ∨ s.2 = j.2 := by
    cases hi : i.2 <;> cases hj : j.2 <;> cases hs : s.2 <;> simp_all
  exact hm.elim (fun h => Or.inl (Prod.ext (hagree s hs) h))
    (fun h => Or.inr (Prod.ext ((hagree s hs).trans hj.symm) h))
omit [T2Space M] in
theorem adQA {ε : ℝ} (oT : ε ≤ P.width)
    {i j : Bool × Bool} (hij : i ≠ j) {q : M} (hqp : q ≠ p)
    (hq : q ∈ P.a7C i ε) (hqj : q ∈ P.a3F j) :
    ∀ s, q ∈ P.a3F s → s = i ∨ s = j := by
  have hagree (s : Bool × Bool) (hs : q ∈ P.a3F s) : s.2 = i.2 := by
    by_contra h
    exact hqp (P.hq9 (Ne.symm h) oT ⟨hq, hs⟩)
  have hj := hagree j hqj
  have hne : i.1 ≠ j.1 := fun h => hij (Prod.ext h hj.symm)
  intro s hs
  have hm : s.1 = i.1 ∨ s.1 = j.1 := by
    cases hi : i.1 <;> cases hj : j.1 <;> cases hs : s.1 <;> simp_all
  exact hm.elim (fun h => Or.inl (Prod.ext h (hagree s hs)))
    (fun h => Or.inr (Prod.ext h ((hagree s hs).trans hj.symm)))
omit [T2Space M] in
theorem r44 (i : Bool × Bool) (vertical : Bool)
    {ε : ℝ} (hε : 0 ≤ ε) (oT : ε < P.width) :
    P.aBb i (if vertical then (0, ε) else (ε, 0)) ∈ P.bcU := by
  rw [P.adK8]
  refine ⟨m8.symm
    (aey P.center i (if vertical then (0, ε) else (ε, 0))), ?_, rfl⟩
  rw [adLi]
  change (aey P.center i (if vertical then (0, ε) else (ε, 0))).1 ∈
      Ioo (P.center.1 - P.width) (P.center.1 + P.width) ∧
    (aey P.center i (if vertical then (0, ε) else (ε, 0))).2 ∈
      Ioo (P.center.2 - P.width) (P.center.2 + P.width)
  rcases i with ⟨i, j⟩
  cases vertical <;> cases i <;> cases j <;>
    simp only [awP, Bool.false_eq_true, ite_false, ite_true,
      neg_zero, zero_add, mem_Ioo] <;>
    constructor <;> constructor <;> linarith [P.anr]
theorem adQB : P.carrier ⊆ closure (⋃ i, P.ab0 i) := by
  rw [← P.nxd]
  apply iUnion_subset
  intro i
  rw [← P.r2O i]
  exact closure_mono (subset_iUnion (fun i => P.ab0 i) i)
end aeO
namespace afO
universe u
variable {M : Type u} [Qe M] [T2Space M]
  [Qh (Qc ℝ (Fin 2)) M] [Qn (𝓡 2) ∞ M]
variable (D : afO (M := M))
omit [T2Space M] in
theorem r45 (a : D.ajr) (terminal : Bool)
    {cut : ℝ} (j8 : cut ∈ Ioo (0 : ℝ) 1) :
    D.ahk a terminal cut ∈ (D.edge a.1 a.2).map '' Ioo (0 : ℝ) 1 := by
  cases terminal
  · exact ⟨cut, j8, rfl⟩
  · exact ⟨1 - cut, ⟨by linarith [j8.2], by linarith [j8.1]⟩, rfl⟩
omit [T2Space M] in
theorem adQC (a : D.ajr) (terminal : Bool)
    {cut : ℝ} (j8 : cut ∈ Ioo (0 : ℝ) 1) (R : D.regions) :
    D.ahk a terminal cut ∈ frontier (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) ↔
        R = D.biG a ∨ R = D.biH a := by
  cases terminal
  · exact D.fF8 a cut j8 R
  · exact D.fF8 a (1 - cut)
      ⟨by linarith [j8.2], by linarith [j8.1]⟩ R
theorem adQD
    {p : M} (P : aeO D.radius p)
    (region : Bool × Bool → D.regions)
    (aus : ∀ i, P.ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i))
    {q : M} (hqP : q ∈ P.bcU) {i j : Bool × Bool}
    (cL3 : ∀ s, q ∈ P.a3F s → s = i ∨ s = j)
    (R : D.regions)
    (hqR : q ∈ frontier (connectedComponentIn
      (acU D.centers D.radius)ᶜ R)) :
    R = region i ∨ R = region j := by
  classical
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Qc ℝ (Fin 2)) M
  let K : Set M := ⋃ s : {s : Bool × Bool // s ≠ i ∧ s ≠ j}, P.a3F s
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun s => (P.r2N s).isClosed)
  have hqK : q ∉ K := by
    intro hq
    obtain ⟨s, hs⟩ := mem_iUnion.mp hq
    exact (cL3 s hs).elim s.property.1 s.property.2
  let N := P.bcU ∩ Kᶜ
  have hN : IsOpen N := P.ghz.inter hK.isOpen_compl
  have hqN : q ∈ N := ⟨hqP, hqK⟩
  let U := connectedComponentIn (acU D.centers D.radius)ᶜ R
  have hU : IsOpen U := (d4p D.centers D.radius).isOpen_compl.connectedComponentIn
  obtain ⟨z, hzN, hzU⟩ := mem_closure_iff.mp hqR.1 N hN hqN
  have adQE := P.adQB (P.dK7 hzN.1)
  obtain ⟨w, hw, adQF⟩ := mem_closure_iff.mp adQE (N ∩ U) (hN.inter hU) ⟨hzN, hzU⟩
  obtain ⟨s, hs⟩ := mem_iUnion.mp adQF
  have hsi : s = i ∨ s = j := by
    by_contra h
    push Not at h
    exact hw.1.2 (mem_iUnion.mpr ⟨⟨s, h⟩, P.kzV s hs⟩)
  have bSl : R = region s := Subtype.ext
    (D.i8J R R.property (region s) (region s).property
      ((connectedComponentIn_eq hw.2).trans (connectedComponentIn_eq (aus s hs)).symm))
  exact hsi.elim (fun h => Or.inl (bSl.trans (congrArg region h)))
    (fun h => Or.inr (bSl.trans (congrArg region h)))
theorem adQG
    {p : D.vertices} {P : aeO D.radius (p : M)}
    {x : Bool × Bool → M} (B : aeO.aqm P x)
    (region : Bool × Bool → D.regions)
    (aus : ∀ i, P.ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i))
    (hclosed : ∀ i, P.a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region i)))
    (a : D.ajr) (terminal : Bool) {cut : ℝ}
    (j8 : cut ∈ Ioo (0 : ℝ) 1) {i j : Bool × Bool} (hij : i ≠ j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (j6 : ∀ s, s = i ∨ s = j →
      ((B.face s).boundary k).map 1 = D.ahk a terminal cut) :
    region i ≠ region j ∧
      (∀ R : D.regions, R = region i ∨ R = region j ↔
        R = D.biG a ∨ R = D.biH a) ∧
      D.ahk a terminal cut ∈ P.bcU ∧
      (∀ s, D.ahk a terminal cut ∈ P.a3F s ↔ s = i ∨ s = j) ∧
      ∀ s, D.ahk a terminal cut ∈ (B.face s).carrier ↔ s = i ∨ s = j := by
  let q := D.ahk a terminal cut
  have bpi (s : Bool × Bool) (hs : s = i ∨ s = j) : q ∈ (B.face s).carrier :=
    (B.face s).aoL.frontier_subset
      ((B.face s).aPE k ⟨1, by norm_num, j6 s hs⟩)
  have hqi := bpi i (Or.inl rfl)
  have hqj := bpi j (Or.inr rfl)
  have a7I : q ≠ (p : M) := by
    intro h
    have hqV : q ∈ (D.vertices : Set M) := h.symm ▸ p.property
    exact disjoint_left.mp (D.r46 a)
      (D.r45 a terminal j8) hqV
  have hqP : q ∈ P.bcU := by
    rcases hk with rfl | rfl
    · have heq : q = P.aBb i (0, B.scale) := by
        simpa only [one_mul] using (j6 i (Or.inl rfl)).symm.trans
          (B.dkV i 1 (by norm_num))
      rw [heq]
      exact P.r44 i true B.iO.le B.c8r
    · have heq : q = P.aBb i (B.scale, 0) := by
        simpa only [one_mul] using (j6 i (Or.inl rfl)).symm.trans
          (B.c8l i 1 (by norm_num))
      rw [heq]
      exact P.r44 i false B.iO.le B.c8r
  have cL3 : ∀ s, q ∈ P.a3F s → s = i ∨ s = j := by
    rcases hk with rfl | rfl
    · apply P.adQA B.c8r.le hij a7I
        ?_ (B.c1g_sector j hqj)
      rw [← B.dkX i]
      exact ⟨1, by norm_num, j6 i (Or.inl rfl)⟩
    · apply P.adQz B.c8r.le hij a7I
        ?_ (B.c1g_sector j hqj)
      rw [← B.c8t i]
      exact ⟨1, by norm_num, j6 i (Or.inl rfl)⟩
  have hqK : q ∈ acU D.centers D.radius := by
    rw [← D.cGI]
    exact mem_iUnion.mpr ⟨a, image_mono Ioo_subset_Icc_self
      (D.r45 a terminal j8)⟩
  have cW (s : Bool × Bool) (hs : s = i ∨ s = j) :
      q ∈ frontier (connectedComponentIn (acU D.centers D.radius)ᶜ (region s)) := by
    refine ⟨hclosed s (B.c1g_sector s (bpi s hs)), ?_⟩
    intro hq
    exact connectedComponentIn_subset _ _ (interior_subset hq) hqK
  have a2U (R : D.regions) : R = region i ∨ R = region j ↔
      R = D.biG a ∨ R = D.biH a := by
    rw [← D.adQC a terminal j8 R]
    constructor
    · rintro (rfl | rfl)
      · exact cW i (Or.inl rfl)
      · exact cW j (Or.inr rfl)
    · exact D.adQD P region aus hqP cL3 R
  have hne : region i ≠ region j := by
    intro h
    have hl := (a2U (D.biG a)).mpr (Or.inl rfl)
    have hr := (a2U (D.biH a)).mpr (Or.inr rfl)
    have hli : D.biG a = region i := hl.elim id (fun he => he.trans h.symm)
    have hri : D.biH a = region i := hr.elim id (fun he => he.trans h.symm)
    exact D.eJU a (hli.trans hri.symm)
  exact ⟨hne, a2U, hqP,
    fun s => ⟨cL3 s, fun hs => B.c1g_sector s (bpi s hs)⟩,
    fun s => ⟨fun hs => cL3 s (B.c1g_sector s hs), bpi s⟩⟩
theorem nx3
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (p : D.vertices) (a : D.ajr) (terminal : Bool) {cut : ℝ}
    (j8 : cut ∈ Ioo (0 : ℝ) 1) {i j : Bool × Bool} (hij : i ≠ j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (j6 : ∀ s, s = i ∨ s = j →
      (((B p).face s).boundary k).map 1 = D.ahk a terminal cut) :
    region p i ≠ region p j ∧
      (∀ R : D.regions, R = region p i ∨ R = region p j ↔
        R = D.biG a ∨ R = D.biH a) ∧
      ∀ v s, D.ahk a terminal cut ∈ ((B v).face s).carrier ↔
        v = p ∧ (s = i ∨ s = j) := by
  obtain ⟨hne, a2U, _, _, hcap⟩ := D.adQG (B p) (region p)
    (aus p) (hclosed p) a terminal j8 hij k hk j6
  refine ⟨hne, a2U, ?_⟩
  intro v s
  constructor
  · intro hq
    have hvp : v = p := by
      by_contra h
      exact disjoint_left.mp (hdisjoint v p h) ((B v).d1r s hq)
        ((B p).d1r i ((hcap i).mpr (Or.inl rfl)))
    subst v
    exact ⟨rfl, (hcap s).mp hq⟩
  · rintro ⟨rfl, hs⟩
    exact (hcap s).mpr hs
def aYG
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions) (R : D.regions) : Set M :=
  ⋃ a : {a : D.vertices × (Bool × Bool) // region a.1 a.2 = R},
    ((B a.1.1).face a.1.2).carrier
omit [T2Space M] in
theorem jlM
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions) (R : D.regions) :
    Qg (D.aYG B region R) :=
  isCompact_iUnion (fun a => ((B a.1.1).face a.1.2).gvA)
omit [T2Space M] in
theorem nxN
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions) (R : D.regions) :
    D.aYG B region R ⊆ ⋃ p, ⋃ s, ((B p).face s).carrier := by
  intro q hq
  obtain ⟨a, ha⟩ := mem_iUnion.mp hq
  exact mem_iUnion.mpr ⟨a.1.1, mem_iUnion.mpr ⟨a.1.2, ha⟩⟩
theorem r4n
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions) (R : D.regions) :
    IsClosed (D.aYG B region R) :=
  isClosed_iUnion_of_finite (fun a => ((B a.1.1).face a.1.2).aoL)
theorem n4i
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions)
    {p : D.vertices} {i : Bool × Bool} {R : D.regions} {q : M}
    (wD : region p i = R)
    (hunique : ∀ v s, q ∈ ((B v).face s).carrier → region v s = R → v = p ∧ s = i) :
    ∃ N : Set M, IsOpen N ∧ q ∈ N ∧
      N ∩ D.aYG B region R = N ∩ ((B p).face i).carrier := by
  classical
  let K : Set M := ⋃ a : {a : D.vertices × (Bool × Bool) //
      region a.1 a.2 = R ∧ a ≠ (p, i)}, ((B a.1.1).face a.1.2).carrier
  have hK : IsClosed K := isClosed_iUnion_of_finite
    (fun a => ((B a.1.1).face a.1.2).aoL)
  have hqK : q ∉ K := by
    intro hq
    obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    obtain ⟨hp, hi⟩ := hunique a.1.1 a.1.2 ha a.property.1
    exact a.property.2 (Prod.ext hp hi)
  refine ⟨Kᶜ, hK.isOpen_compl, hqK, ?_⟩
  apply subset_antisymm
  · rintro z ⟨hzK, hz⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    by_cases h : a.val = (p, i)
    · obtain ⟨hp, hi⟩ := Prod.mk.inj h
      subst p i
      exact ⟨hzK, ha⟩
    · exact False.elim (hzK (mem_iUnion.mpr ⟨⟨a.val, a.property, h⟩, ha⟩))
  · rintro z ⟨hzK, hz⟩
    exact ⟨hzK, mem_iUnion.mpr ⟨⟨(p, i), wD⟩, hz⟩⟩
theorem adQH
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    {x : D.vertices → Bool × Bool → M}
    (B : ∀ p, aeO.aqm (P p) (x p))
    (region : D.vertices → Bool × Bool → D.regions)
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (p : D.vertices) (a : D.ajr) (terminal : Bool) {cut : ℝ}
    (j8 : cut ∈ Ioo (0 : ℝ) 1) {i j : Bool × Bool} (hij : i ≠ j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (j6 : ∀ s, s = i ∨ s = j →
      (((B p).face s).boundary k).map 1 = D.ahk a terminal cut)
    (R : D.regions) (hR : R = D.biG a ∨ R = D.biH a) :
    ∃ (s : Bool × Bool) (N : Set M), (s = i ∨ s = j) ∧ region p s = R ∧
      IsOpen N ∧ D.ahk a terminal cut ∈ N ∧
      D.ahk a terminal cut ∈ ((B p).face s).carrier ∧
      (∀ v t, D.ahk a terminal cut ∈ ((B v).face t).carrier →
        region v t = R → v = p ∧ t = s) ∧
      N ∩ D.aYG B region R = N ∩ ((B p).face s).carrier := by
  obtain ⟨hne, a2U, hcap⟩ := D.nx3 P B region hdisjoint
    aus hclosed p a terminal j8 hij k hk j6
  obtain ⟨s, hs, hsR⟩ : ∃ s, (s = i ∨ s = j) ∧ region p s = R := by
    rcases (a2U R).mpr hR with h | h
    · exact ⟨i, Or.inl rfl, h.symm⟩
    · exact ⟨j, Or.inr rfl, h.symm⟩
  have hunique : ∀ v t, D.ahk a terminal cut ∈ ((B v).face t).carrier →
      region v t = R → v = p ∧ t = s := by
    intro v t ht htR
    obtain ⟨rfl, ht⟩ := (hcap v t).mp ht
    refine ⟨rfl, ?_⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · rfl
    · exact False.elim (hne (hsR.trans htR.symm))
    · exact False.elim (hne (htR.trans hsR.symm))
    · rfl
  obtain ⟨N, hN, hqN, heq⟩ :=
    D.n4i B region hsR hunique
  exact ⟨s, N, hs, hsR, hN, hqN, (hcap p s).mpr ⟨rfl, hs⟩, hunique, heq⟩
omit [T2Space M] in
theorem kAh
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s))) (R : D.regions) :
    D.aYG B region R ⊆
      (chartAt (Qc ℝ (Fin 2)) (chart R)).source := by
  intro q hq
  obtain ⟨a, ha⟩ := mem_iUnion.mp hq
  have h := (B a.1.1).cGO a.1.2 ha
  simpa only [a.property] using h
omit [T2Space M] in
theorem adOb
    {P : ∀ p : D.vertices, aeO D.radius (p : M)}
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s))) (R : D.regions) :
    IsClosed ((chartAt (Qc ℝ (Fin 2)) (chart R)) '' D.aYG B region R) :=
  ((D.jlM B region R).image_of_continuousOn
    ((chartAt (Qc ℝ (Fin 2)) (chart R)).continuousOn.mono
      (D.kAh region chart B R))).isClosed
theorem adOf
    (P : ∀ p : D.vertices, aeO D.radius (p : M))
    (region : D.vertices → Bool × Bool → D.regions) (chart : D.regions → M)
    (B : ∀ p, aeO.aqm (P p)
      (fun s => chart (region p s)))
    (hdisjoint : ∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier)
    (aus : ∀ p i, (P p).ab0 i ⊆ connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i))
    (hclosed : ∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ (region p i)))
    (p : D.vertices) (a : D.ajr) (terminal : Bool) {cut : ℝ}
    (j8 : cut ∈ Ioo (0 : ℝ) 1) {i j : Bool × Bool} (hij : i ≠ j)
    (k : Fin 3) (hk : k = 1 ∨ k = 2)
    (j6 : ∀ s, s = i ∨ s = j →
      (((B p).face s).boundary k).map 1 = D.ahk a terminal cut)
    (biy : ∀ s, s = i ∨ s = j → ∃ A : OpenPartialHomeomorph ℝ ℝ,
      A (B p).scale = cut ∧ Icc 0 (B p).scale ⊆ A.source ∧
      StrictMonoOn A A.source ∧ ContDiffOn ℝ ∞ A A.source ∧
      ∀ u ∈ Icc 0 (B p).scale, D.ahk a terminal (A u) =
        (P p).aBb s (if k = 1 then (0, u) else (u, 0)))
    (R : D.regions) (hR : R = D.biG a ∨ R = D.biH a) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)
    ∃ (s : Bool × Bool) (ℓ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (W : Set (EuclideanSpace ℝ (Fin 2))),
      (s = i ∨ s = j) ∧ region p s = R ∧ IsOpen W ∧
      c (D.ahk a terminal cut) ∈ W ∧
      0 < ℓ (deriv (c ∘ D.ahk a terminal) cut) ∧
      (if terminal then ℓ (deriv (c ∘ (D.edge a.1 a.2).map) (1 - cut)) < 0
       else 0 < ℓ (deriv (c ∘ (D.edge a.1 a.2).map) cut)) ∧
      (∀ t : ℝ, ℓ ((1 - t) • (B p).aC0 s ((B p).scale, 0) +
        t • (B p).aC0 s (0, (B p).scale) -
          c (D.ahk a terminal cut)) = 0) ∧
      ∀ z ∈ (c '' D.aYG B region R) ∩ W,
        ℓ (z - c (D.ahk a terminal cut)) ≤ 0 := by
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (chart R)
  obtain ⟨s, N, hs, hsR, hN, hqN, bpi, _, bNh⟩ :=
    D.adQH P B region hdisjoint aus hclosed
      p a terminal j8 hij k hk j6 R hR
  obtain ⟨A, hAt, hsource, hmono, hA, aak⟩ := biy s hs
  have eHN : ∀ u ∈ Icc 0 (B p).scale, D.ahk a terminal (A u) =
      (P p).aBb s (if decide (k = 1) then (0, u) else (u, 0)) := by
    simpa only [decide_eq_true_eq] using aak
  obtain ⟨ℓ, W, hW, hqW, hpos, hsign, ahd, hsep⟩ :=
    D.adQn (B p) s a terminal (decide (k = 1))
      A hAt hsource hmono hA eHN
  simp only [hsR] at hqW hpos hsign ahd hsep
  have aWh : D.ahk a terminal cut ∈ c.source := by
    simpa only [hsR] using (B p).cGO s bpi
  let W' := W ∩ c '' (N ∩ c.source)
  have hW' : IsOpen W' := hW.inter
    (c.isOpen_image_of_subset_source (hN.inter c.open_source) inter_subset_right)
  have hqW' : c (D.ahk a terminal cut) ∈ W' :=
    ⟨hqW, D.ahk a terminal cut, ⟨hqN, aWh⟩, rfl⟩
  refine ⟨s, ℓ, W', hs, hsR, hW', hqW', hpos, hsign, ahd, ?_⟩
  rintro z ⟨⟨q, hq, hqz⟩, hzW, v, hv, hvz⟩
  have aWh := D.kAh region chart B R hq
  have hqv : q = v := c.injOn aWh hv.2 (hqz.trans hvz.symm)
  have hqN : q ∈ N := hqv.symm ▸ hv.1
  have bpi : q ∈ ((B p).face s).carrier :=
    (bNh ▸ (show q ∈ N ∩ D.aYG B region R from ⟨hqN, hq⟩)).2
  have hz : ℓ (c q - c (D.ahk a terminal cut)) ≤ 0 :=
    hsep q bpi (hqz ▸ hzW)
  rwa [hqz] at hz
end afO
end PoincareMT.Topology.Surface
end
