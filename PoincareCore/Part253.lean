/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Convex.PathConnected
import PoincareCore.Part246
import PoincareCore.Part245
import PoincareCore.Part248
import PoincareCore.Part250
import PoincareCore.Part249
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => IsSimplyConnected
local notation:max "Qg" => IsPathConnected
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zXp (D : adw v g B)
    (hg : Continuous g) {a : Real} (ha : 0 < a) (ha1 : a < 1)
    (hbound : ∀ p ∉ (D.chart '' closedBall (0 : E2) 1) ∩
      {p : S2 | a < (inner Real v (g p) - D.center) / D.scale},
        (inner Real v (g p) - D.center) / D.scale ≤ a) :
    ∃ F : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y : E3, (inner Real v y - D.center) / D.scale ≤ (1+a)/2 → F y = y) ∧
      (∀ p ∉ (D.chart '' closedBall (0 : E2) 1) ∩
        {p : S2 | a < (inner Real v (g p) - D.center) / D.scale}, F (g p) = g p) ∧
      (∀ p ∉ (D.chart '' closedBall (0 : E2) 1) ∩
        {p : S2 | a < (inner Real v (g p) - D.center) / D.scale},
          (fun q => F (g q)) =ᶠ[𝓝 p] g) ∧
      range (fun p => F (g p)) =
        (fun p => F (g p)) '' ((D.chart '' closedBall (0 : E2) 1) ∩
          {p : S2 | a < (inner Real v (g p) - D.center) / D.scale})ᶜ ∪
        agE D.avY (D.center+D.scale*a) D.scale D.aIq
          D.aBK '' ah3 v := by
  obtain ⟨φ, _, _, _, F, _, _, hfix, _, himage⟩ :=
    j7H D.avY D.center D.scale D.aIq
      D.aBK ha ha1
  refine ⟨F, hfix, ?_, ?_, ?_⟩
  · intro p hp
    exact hfix (g p) ((hbound p hp).trans (by linarith))
  · intro p hp
    have hH : Continuous (fun q => (inner Real v (g q) - D.center) / D.scale) :=
      (((innerSL Real v).continuous.comp hg).sub continuous_const).div_const D.scale
    have hlt : (inner Real v (g p) - D.center) / D.scale < (1+a)/2 :=
      (hbound p hp).trans_lt (by linarith)
    filter_upwards [hH.continuousAt.eventually (gt_mem_nhds hlt)] with q hq
    exact hfix (g q) hq.le
  · change range (F ∘ g) = _
    rw [range_comp, D.zXq a, image_union, himage]
    rw [← image_comp]
    rfl
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
namespace adw
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem mwZ
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) {a b : Real} (hab : a < b)
    (hbounds : ∀ p ∈ C, inner Real v (g p) ∈ Icc a b)
    (ha : ∃ p ∈ C, inner Real v (g p) = a)
    (hb : ∃ p ∈ C, inner Real v (g p) = b)
    (l7 : ∀ p ∈ C,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (a - δ) (b + δ) ∧
      ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
      ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (a - δ) (b + δ) → inner Real v (g (F (q, t))) = t) ∧
      C = F '' (univ ×ˢ Icc a b) := by
  obtain ⟨h, hh, adD, hreg, _⟩ :=
    zVz L hpair hg lP a b l7
  obtain ⟨p, hp, hpa⟩ := ha
  have hpa' : h p = a := (adD p hp).eq_of_nhds.trans hpa
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, _, sW⟩ :=
    iIH hh hab hreg p hpa'
  have mw0 : EqOn h (fun q => inner Real v (g q)) C :=
    fun q hq => (adD q hq).eq_of_nhds
  have hcover : C ⊆ F '' (univ ×ˢ Icc a b) := by
    rw [sW]
    apply hC.subset_connectedComponentIn hp
    intro q hq
    change h q ∈ Icc a b
    rw [mw0 hq]
    exact hbounds q hq
  have d2O : C = F '' (univ ×ˢ Icc a b) :=
    zVA L hpair lP hC F hδ hFs hF hFi hh.continuous.continuousOn
      ju mw0 hcover ⟨p, hp, hpa'⟩ (by
        obtain ⟨q, hq, hqb⟩ := hb
        exact ⟨q, hq, (mw0 hq).trans hqb⟩)
  let V : Set S2 := interior {q : S2 | h q = inner Real v (g q)}
  have hCV : C ⊆ V := fun q hq => mem_interior_iff_mem_nhds.mpr (adD q hq)
  let U : Set (S1 × Real) := F.source ∩ F ⁻¹' V
  have hU : IsOpen U := F.isOpen_inter_preimage isOpen_interior
  have hKU : univ ×ˢ Icc a b ⊆ U := by
    rintro ⟨q, t⟩ hqt
    refine ⟨hFs ▸ ⟨mem_univ _, ⟨by linarith [hqt.2.1], by linarith [hqt.2.2]⟩⟩, ?_⟩
    exact hCV (d2O ▸ mem_image_of_mem F hqt)
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_univ.prod isCompact_Icc).exists_thickening_subset_open hU hKU
  let S : Set (S1 × Real) := univ ×ˢ Ioo (a - ε) (b + ε)
  have hSU : S ⊆ U := by
    rintro ⟨q, t⟩ hqt
    apply hthick
    by_cases hta : t < a
    · apply mem_thickening_iff.mpr
      refine ⟨(q, a), ⟨mem_univ _, ⟨le_rfl, hab.le⟩⟩, ?_⟩
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_neg (sub_neg.mpr hta),
        max_eq_right (by linarith : 0 ≤ -(t - a))]
      linarith [hqt.2.1]
    · by_cases hbt : b < t
      · apply mem_thickening_iff.mpr
        refine ⟨(q, b), ⟨mem_univ _, ⟨hab.le, le_rfl⟩⟩, ?_⟩
        simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_pos (sub_pos.mpr hbt),
          max_eq_right (by linarith : 0 ≤ t - b)]
        linarith [hqt.2.2]
      · exact self_subset_thickening hε _ ⟨mem_univ _, ⟨le_of_not_gt hta, le_of_not_gt hbt⟩⟩
  have hSs : S ⊆ F.source := hSU.trans inter_subset_left
  let G := F.restrOpen S (isOpen_univ.prod isOpen_Ioo)
  have hGs : G.source = S := by
    exact inter_eq_right.mpr hSs
  refine ⟨ε, hε, G, hGs, hF.mono (show G.source ⊆ F.source from inter_subset_left),
    hFi.mono (show G.target ⊆ F.target from inter_subset_left), ?_, ?_⟩
  · intro q t ht
    have hqt : (q, t) ∈ S := ⟨mem_univ _, ht⟩
    have hV : F (q, t) ∈ V := (hSU hqt).2
    have heq := (interior_subset : V ⊆ {q : S2 | h q = inner Real v (g q)}) hV
    exact heq.symm.trans (ju q t (hFs ▸ hSs hqt).2)
  · exact d2O
end adw
namespace amr
theorem mwZ
    {v : E3} {f g : S2 → E3} (P : amr v f g)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (adJ : P.a4M) {B : Set Real}
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (l7 : ∀ p ∈ P.core,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (g q)) p ≠ 0) :
    ∃ D ∈ L, ∃ E ∈ L, D.center < E.center ∧
      ∃ δ : Real, 0 < δ ∧ ∃ F : Qa (S1 × Real) S2,
        F.source = univ ×ˢ Ioo (D.center - δ) (E.center + δ) ∧
        ContMDiffOn Iprod (𝓡 2) ∞ F F.source ∧
        ContMDiffOn (𝓡 2) Iprod ∞ F.symm F.target ∧
        (∀ q t, t ∈ Ioo (D.center - δ) (E.center + δ) →
          inner Real v (g (F (q, t))) = t) ∧
        P.core = F '' (univ ×ˢ Icc D.center E.center) := by
  obtain ⟨D, hD, E, hE, ha, hb, hbounds, hlt, _, _⟩ :=
    P.zVB hg adJ L hpair lP l7
  exact ⟨D, hD, E, hE, hlt,
    adw.mwZ L hpair hg lP
      (P.cKi adJ).isPreconnected hlt hbounds ha hb l7⟩
end amr
end Poincare.Manifold.kG
end
end
section
open Set Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
open PoincareMT.aY.a57
theorem aaZl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Bool → Type*} [∀ b, Finite (ι b)]
    (R : Bool → Set E) (a r : ∀ b, ι b → Set V4)
    (ha : ∀ b j, c8 V3 (a b j) (r b j))
    (haS : ∀ b j, a b j ⊆ sphere)
    (hopen : ∀ b j, IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a b j \ r b j)))
    (hdis : ∀ b, Pairwise fun j k => Disjoint (a b j) (a b k)) (i : ∀ b, ι b)
    (C : ∀ b, R b ≃ₜ (sphere \ ⋃ j, a b j \ r b j : Set V4))
    (hC : ∀ b, (C b).f8)
    {d q : Set E} (hd : c8 P2 d q)
    (kS : R false ∩ R true = d)
    (bza : ∀ b (x : R b), (x : E) ∈ d → (C b x : V4) ∈ r b (i b))
    (hout : ∀ b, ∃ x : R b, (C b x : V4) ∈ r b (i b) ∧ (x : E) ∉ d) :
    let s : Bool → Set E := fun b => (Subtype.val : R b → E) ''
      ((fun x : R b => (C b x : V4)) ⁻¹' r b (i b))
    let outer := (s false \ (d \ q)) ∪ (s true \ (d \ q))
    let J := (b : Bool) × {j : ι b // j ≠ i b}
    let m : J → Set E := fun j => (Subtype.val : R j.1 → E) ''
      ((fun x : R j.1 => (C j.1 x : V4)) ⁻¹' r j.1 j.2)
    ∃ c t : J → Set V4,
      (∀ j, c8 V3 (c j) (t j)) ∧
      (∀ j, c j ⊆ lower \ aAh) ∧ (∀ j, Disjoint upper (c j)) ∧
      Pairwise (fun j k => Disjoint (c j) (c k)) ∧
      ∃ (L : SimplicialComplex ℝ E)
        (F : (R false ∪ R true : Set E) ≃ₜ
          (sphere \ ((upper \ aAh) ∪ ⋃ j, c j \ t j) : Set V4)),
        L.faces.Finite ∧ L.space = R false ∪ R true ∧ F.f8 ∧
        (∀ j (x : (R false ∪ R true : Set E)), (x : E) ∈ m j ↔ (F x : V4) ∈ t j) ∧
        (∀ j, (fun x : (R false ∪ R true : Set E) => (F x : V4)) ''
          ((Subtype.val : (R false ∪ R true : Set E) → E) ⁻¹' m j) = t j) ∧
        (∀ x : (R false ∪ R true : Set E), (x : E) ∈ outer ↔ (F x : V4) ∈ aAh) ∧
        (fun x : (R false ∪ R true : Set E) => (F x : V4)) ''
          ((Subtype.val : (R false ∪ R true : Set E) → E) ⁻¹' outer) = aAh := by
  dsimp only
  let B := fun b => sphere \ (a b (i b) \ r b (i b))
  let P := fun b : Bool => if b then bUX 0 1 else bUX (-1) 0
  let S := fun b : Bool => if b then (rE 0 1 ∪ aA7 0) ∪ aA7 1
    else (rE (-1) 0 ∪ aA7 (-1)) ∪ aA7 0
  let J := (b : Bool) × {j : ι b // j ≠ i b}
  let p := fun b => sphere \ ⋃ j, a b j \ r b j
  let m : J → Set E := fun j => (Subtype.val : R j.1 → E) ''
    ((fun x : R j.1 => (C j.1 x : V4)) ⁻¹' r j.1 j.2)
  let s : Bool → Set E := fun b => (Subtype.val : R b → E) ''
    ((fun x : R b => (C b x : V4)) ⁻¹' r b (i b))
  let outer := (s false \ (d \ q)) ∪ (s true \ (d \ q))
  obtain ⟨f,n,N,abp,hnorm,hagree,kg3,aaZM⟩ :=
    aaZE R a r ha haS hopen hdis i C hC hd kS bza hout
  let c : J → Set P3 := fun j => n j.1 '' a j.1 j.2
  let t : J → Set P3 := fun j => n j.1 '' r j.1 j.2
  let Q := fun b => P b \ ⋃ j : {j : ι b // j ≠ i b}, (n b '' a b j) \ (n b '' r b j)
  have hB (b : Bool) := kgT
    (a b) (r b) (ha b) (haS b) (hopen b) (hdis b) (i b)
  have bYw (b : Bool) (j : {j : ι b // j ≠ i b}) :
      c8 V3 (n b '' a b j) (n b '' r b j) ∧
        n b '' a b j ⊆ P b \ S b := by
    have hj := (hB b).2.1 j
    refine ⟨(ha b j).aqT (hnorm b).2.1 (hj.trans sdiff_subset)
      (hnorm b).2.2.1, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hv := (hnorm b).2.2.2.1 ⟨x,(hj hx).1⟩
    refine ⟨hv ▸ (N b ⟨x,(hj hx).1⟩).property,?_⟩
    intro hs
    exact (hj hx).2 (((hnorm b).2.2.2.2 _).mpr (hv.symm ▸ hs))
  have c30 : P false ∩ P true = aA7 0 := by
    ext x
    change ((x.1 ∈ alF.base 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 0) ∧
      (x.1 ∈ alF.base 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1)) ↔
      x.1 ∈ alF.base 1 ∧ x.2 = 0
    constructor
    · intro hx
      exact ⟨hx.1.1,le_antisymm hx.1.2.2 hx.2.2.1⟩
    · rintro ⟨hx,heq⟩
      rw [heq]
      exact ⟨⟨hx,by norm_num⟩,hx,by norm_num⟩
  have hdP (b : Bool) : aA7 0 ⊆ P b := by
    cases b
    · exact fun _ hx => (c30.symm.subset hx).1
    · exact fun _ hx => (c30.symm.subset hx).2
  have hdS (b : Bool) : aA7 0 ⊆ S b := by
    cases b
    · exact subset_union_right
    · exact subset_union_right.trans subset_union_left
  have mD (b : Bool) (j : {j : ι b // j ≠ i b}) :
      Disjoint (n b '' a b j) (P (!b)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hi : x ∈ aA7 0 := by
      cases b
      · exact c30.subset ⟨((bYw false j).2 hx).1,hy⟩
      · exact c30.subset ⟨hy,((bYw true j).2 hx).1⟩
    exact ((bYw b j).2 hx).2 (hdS b hi)
  have f4x : Pairwise fun j k : J => Disjoint (c j) (c k) := by
    have aap (b : Bool) : Pairwise fun j k : {j : ι b // j ≠ i b} =>
        Disjoint (n b '' a b j) (n b '' a b k) := by
      intro j k hjk
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,hxy⟩ ⟨z,hz,hzy⟩
      have hxz := (hnorm b).2.2.1 ((hB b).2.1 j hx).1 ((hB b).2.1 k hz).1
        (hxy.trans hzy.symm)
      exact disjoint_left.mp (hdis b (Subtype.val_injective.ne hjk)) hx (hxz.symm ▸ hz)
    rintro ⟨b,j⟩ ⟨b',k⟩ hne
    cases b <;> cases b'
    · exact aap false (fun hjk => hne (by cases hjk; rfl))
    · exact (mD false j).mono_right ((bYw true k).2.trans sdiff_subset)
    · exact (mD true j).mono_right ((bYw false k).2.trans sdiff_subset)
    · exact aap true (fun hjk => hne (by cases hjk; rfl))
  have kH (j : J) : c j ⊆ bUX (-1) 0 \ S false ∨
      c j ⊆ bUX 0 1 \ S true := by
    rcases j with ⟨b,j⟩
    cases b
    · exact Or.inl (bYw false j).2
    · exact Or.inr (bYw true j).2
  have de6 : (S false \ aA7 0).Nonempty := by
    refine ⟨((0,0),-1),Or.inl (Or.inr ?_),?_⟩
    · norm_num [aA7,alF.base]
    · intro hx
      have hh : (-1 : ℝ) = 0 := hx.2
      norm_num at hh
  have dsg : (S true \ aA7 0).Nonempty := by
    refine ⟨((0,0),1),Or.inr ?_,?_⟩
    · norm_num [aA7,alF.base]
    · intro hx
      have hh : (1 : ℝ) = 0 := hx.2
      norm_num at hh
  obtain ⟨_,g,_,_,_,_,iO9,aEK,cpx,eCB,
      _,G,_,_,hG,_,a7G,a15,mOe⟩ :=
    (dIA (by norm_num : (-1 : ℝ) < 0)).aaXV
      (dIA (by norm_num : (0 : ℝ) < 1)) (e13 0)
      (hdS false) (hdS true) de6 dsg c30 c t (fun j => (bYw j.1 j.2).1) kH f4x
  have bZF (b : Bool) : ∃ e : p b ≃ₜ Q b, e.f8 ∧
      (∀ x : p b, (e x : P3) = n b x) ∧
      ∀ j : {j : ι b // j ≠ i b}, ∀ x : p b,
        (x : V4) ∈ r b j ↔ (e x : P3) ∈ n b '' r b j := by
    have hp := (hB b).2.2.1
    obtain ⟨e,he,hval,hmark⟩ := aaYb (hB b).1
      (fun j : {j : ι b // j ≠ i b} => a b j) (fun j => r b j)
      (fun j => ha b j) (hB b).2.1
      (fun j k hjk => hdis b (Subtype.val_injective.ne hjk))
      (N b) (hnorm b).1 (n b) (hnorm b).2.1 (hnorm b).2.2.1 (hnorm b).2.2.2.1
    exact ⟨(Homeomorph.setCongr hp.symm).trans e,he.setCongr hp rfl,
      (fun x => hval ⟨x,hp.symm.subset x.property⟩),
      fun j x => hmark j ⟨x,hp.symm.subset x.property⟩⟩
  choose u hu aw6 aaZN using bZF
  let e (b : Bool) : R b ≃ₜ Q b := (C b).trans (u b)
  have he (b : Bool) : (e b).f8 := (hC b).trans (hu b)
  have heval (b : Bool) (x : R b) : (e b x : P3) = n b (f b x) :=
    (aw6 b (C b x)).trans (congrArg (n b) ((abp b).2.2 x))
  have qZ8 (b : Bool) (x : R b) : (x : E) ∈ d ↔ (e b x : P3) ∈ aA7 0 := by
    rw [heval]
    exact kg3 b x
  have hdQ (b : Bool) : aA7 0 ⊆ Q b := by
    intro x hx
    refine ⟨hdP b hx,?_⟩
    intro hh
    obtain ⟨j,hj,_⟩ := mem_iUnion.mp hh
    exact ((bYw b j).2 hj).2 (hdS b hx)
  have mJ6 : Q false ∩ Q true = aA7 0 := by
    apply Subset.antisymm
    · exact fun _ hx => c30.subset ⟨hx.1.1,hx.2.1⟩
    · exact fun _ hx => ⟨hdQ false hx,hdQ true hx⟩
  have adq (x : R false) : (x : E) ∈ R true ↔ (e false x : P3) ∈ Q true := by
    constructor
    · intro hx
      exact hdQ true ((qZ8 false x).mp (kS.subset ⟨x.property,hx⟩))
    · intro hx
      exact (kS.symm.subset ((qZ8 false x).mpr
        (mJ6.subset ⟨(e false x).property,hx⟩))).2
  obtain ⟨U,hU,mNT,mNU⟩ := Homeomorph.a8h
    (e false) (e true) (he false) (he true) adq
    (fun x hx hy => (heval false ⟨x,hx⟩).trans
      ((hagree (kS.subset ⟨hx,hy⟩)).trans (heval true ⟨x,hy⟩).symm))
  have aas (b : Bool) (x : R b) :
      (U ⟨x,by cases b; exact Or.inl x.property; exact Or.inr x.property⟩ : P3) = e b x := by
    cases b
    · exact mNT x
    · exact mNU x
  have qZ9 : Q false ∪ Q true =
      (bUX (-1) 0 ∪ bUX 0 1) \ ⋃ j : J, c j \ t j := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with hx | hx
      · refine ⟨Or.inl hx.1,?_⟩
        intro hh
        obtain ⟨⟨b,j⟩,hj,hnr⟩ := mem_iUnion.mp hh
        cases b
        · exact hx.2 (mem_iUnion.mpr ⟨j,hj,hnr⟩)
        · exact disjoint_left.mp (mD true j) hj hx.1
      · refine ⟨Or.inr hx.1,?_⟩
        intro hh
        obtain ⟨⟨b,j⟩,hj,hnr⟩ := mem_iUnion.mp hh
        cases b
        · exact disjoint_left.mp (mD false j) hj hx.1
        · exact hx.2 (mem_iUnion.mpr ⟨j,hj,hnr⟩)
    · intro x hx
      rcases hx.1 with hxf | hxt
      · refine Or.inl ⟨hxf,?_⟩
        intro hh
        obtain ⟨j,hj⟩ := mem_iUnion.mp hh
        exact hx.2 (mem_iUnion.mpr ⟨⟨false,j⟩,hj⟩)
      · refine Or.inr ⟨hxt,?_⟩
        intro hh
        obtain ⟨j,hj⟩ := mem_iUnion.mp hh
        exact hx.2 (mem_iUnion.mpr ⟨⟨true,j⟩,hj⟩)
  let U' := U.trans (Homeomorph.setCongr qZ9)
  have hU' : U'.f8 := hU.setCongr rfl qZ9
  let F := U'.trans G
  have hF : F.f8 := hU'.trans hG
  have hmR (j : J) : m j ⊆ R j.1 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have mOf (j : J) (x : R j.1) : (x : E) ∈ m j ↔ (C j.1 x : V4) ∈ r j.1 j.2 := by
    constructor
    · rintro ⟨y,hy,hyx⟩
      exact (congrArg (fun z : R j.1 => (C j.1 z : V4)) (Subtype.ext hyx)) ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have hmark (j : J) (x : R j.1) : (x : E) ∈ m j ↔ (e j.1 x : P3) ∈ t j :=
    (mOf j x).trans (aaZN j.1 j.2 (C j.1 x))
  have htQ (j : J) : t j ⊆ Q j.1 := by
    rintro _ ⟨x,hx,rfl⟩
    have hxp := (hB j.1).2.2.2 j.2 hx
    rw [← aw6 j.1 ⟨x,hxp⟩]
    exact (u j.1 ⟨x,hxp⟩).property
  have hUm (j : J) (x : (R false ∪ R true : Set E)) :
      (x : E) ∈ m j ↔ (U x : P3) ∈ t j := by
    let er := (e j.1).aqz (hmR j) (htQ j) (hmark j)
    have hRU (b : Bool) : R b ⊆ R false ∪ R true := by
      cases b
      · exact subset_union_left
      · exact subset_union_right
    have hQU (b : Bool) : Q b ⊆ Q false ∪ Q true := by
      cases b
      · exact subset_union_left
      · exact subset_union_right
    exact U.aH0 er ((hmR j).trans (hRU j.1))
      ((htQ j).trans (hQU j.1))
      (fun y => Subtype.ext (aas j.1 ⟨y,hmR j y.property⟩)) x
  have hFmem (j : J) (x : (R false ∪ R true : Set E)) :
      (x : E) ∈ m j ↔ (F x : V4) ∈ g '' t j :=
    (hUm j x).trans (a7G j (U' x))
  have hsR (b : Bool) : s b ⊆ R b := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hSQ (b : Bool) : S b ⊆ Q b := by
    intro x hx
    have hSP : S b ⊆ P b := by
      cases b
      · exact (dIA (by norm_num : (-1 : ℝ) < 0)).1
      · exact (dIA (by norm_num : (0 : ℝ) < 1)).1
    refine ⟨hSP hx,?_⟩
    rintro hh
    obtain ⟨j,hj,_⟩ := mem_iUnion.mp hh
    exact ((bYw b j).2 hj).2 hx
  have hes (b : Bool) (x : R b) : (x : E) ∈ s b ↔ (e b x : P3) ∈ S b := by
    have aaZO : (x : E) ∈ s b ↔ (C b x : V4) ∈ r b (i b) := by
      constructor
      · rintro ⟨y,hy,hyx⟩
        exact (congrArg (fun z : R b => (C b z : V4)) (Subtype.ext hyx)) ▸ hy
      · exact fun hx => ⟨x,hx,rfl⟩
    have mOd : (C b x : V4) ∈ B b :=
      ⟨(C b x).property.1,fun hh => (C b x).property.2 (mem_iUnion.mpr ⟨i b,hh⟩)⟩
    have aeG := (hnorm b).2.2.2.2 ⟨C b x,mOd⟩
    rw [(hnorm b).2.2.2.1] at aeG
    exact aaZO.trans (aeG.trans (by rw [show (e b x : P3) = n b (C b x) from aw6 b (C b x)]))
  have hUs (b : Bool) (x : (R false ∪ R true : Set E)) :
      (x : E) ∈ s b ↔ (U x : P3) ∈ S b := by
    let er := (e b).aqz (hsR b) (hSQ b) (hes b)
    have hRU : R b ⊆ R false ∪ R true := by
      cases b
      · exact subset_union_left
      · exact subset_union_right
    have hQU : Q b ⊆ Q false ∪ Q true := by
      cases b
      · exact subset_union_left
      · exact subset_union_right
    exact U.aH0 er ((hsR b).trans hRU) ((hSQ b).trans hQU)
      (fun y => Subtype.ext (aas b ⟨y,hsR b y.property⟩)) x
  have q0a (x : (R false ∪ R true : Set E)) :
      ((x : E) ∈ d ↔ (U x : P3) ∈ aA7 0) ∧
      ((x : E) ∈ q ↔ (U x : P3) ∈ bzh 0) := by
    have kH (b : Bool) (hx : (x : E) ∈ R b) :
        ((x : E) ∈ d ↔ (U x : P3) ∈ aA7 0) ∧
        ((x : E) ∈ q ↔ (U x : P3) ∈ bzh 0) := by
      have hv : (U x : P3) = n b (f b x) :=
        (aas b ⟨x,hx⟩).trans (heval b ⟨x,hx⟩)
      rw [hv]
      exact ⟨kg3 b ⟨x,hx⟩,aaZM b ⟨x,hx⟩⟩
    rcases x.property with hx | hx
    · exact kH false hx
    · exact kH true hx
  have mOg (x : (R false ∪ R true : Set E)) :
      (x : E) ∈ outer ↔ (U' x : P3) ∈
        (S false \ (aA7 0 \ bzh 0)) ∪ (S true \ (aA7 0 \ bzh 0)) := by
    change ((x : E) ∈ s false ∧ ¬ ((x : E) ∈ d ∧ (x : E) ∉ q)) ∨
      ((x : E) ∈ s true ∧ ¬ ((x : E) ∈ d ∧ (x : E) ∉ q)) ↔ _
    rw [hUs false x,hUs true x,(q0a x).1,(q0a x).2]
    rfl
  have aaZP (x : ((bUX (-1) 0 ∪ bUX 0 1) \ ⋃ j : J, c j \ t j : Set P3)) :
      (x : P3) ∈ (S false \ (aA7 0 \ bzh 0)) ∪
        (S true \ (aA7 0 \ bzh 0)) ↔ (G x : V4) ∈ aAh := by
    constructor
    · intro hx
      exact mOe.subset ⟨x,hx,rfl⟩
    · intro hx
      obtain ⟨y,hy,hyx⟩ := mOe.symm.subset hx
      have hyx' : y = x := G.injective (Subtype.ext hyx)
      exact hyx' ▸ hy
  have e0j (x : (R false ∪ R true : Set E)) :
      (x : E) ∈ outer ↔ (F x : V4) ∈ aAh :=
    (mOg x).trans (aaZP (U' x))
  have iQu := hF
  obtain ⟨_,⟨L,hL,hLs,_⟩,_⟩ := iQu
  refine ⟨(fun j => g '' c j),(fun j => g '' t j),iO9,aEK,cpx,eCB,
    L,F,hL,hLs,hF,hFmem,?_,e0j,?_⟩
  · intro j
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hFmem j x).mp hx
    · intro y hy
      have htT : g '' t j ⊆ sphere \ ((upper \ aAh) ∪ ⋃ j, (g '' c j) \ (g '' t j)) := by
        rw [← a15 j]
        exact image_subset_iff.mpr fun x _ => (G x).property
      let x := F.symm ⟨y,htT hy⟩
      have heq : (F x : V4) = y := congrArg Subtype.val (F.apply_symm_apply _)
      exact ⟨x,(hFmem j x).mpr (heq.symm ▸ hy),heq⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (e0j x).mp hx
    · intro y hy
      have hsT : aAh ⊆ sphere \ ((upper \ aAh) ∪ ⋃ j, (g '' c j) \ (g '' t j)) := by
        exact mOe.symm.subset.trans (image_subset_iff.mpr fun x _ => (G x).property)
      let x := F.symm ⟨y,hsT hy⟩
      have heq : (F x : V4) = y := congrArg Subtype.val (F.apply_symm_apply _)
      exact ⟨x,(e0j x).mpr (heq.symm ▸ hy),heq⟩
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qLL
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R : Set X}
    (E : κ → Type*) [∀ i, Qc (E i)] [∀ i, Qe ℝ (E i)]
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (aP4 : Pairwise fun i j => Disjoint (S i) (S j))
    (aam2 : ∀ i, S i ⊆ interior R) (hR : Qd R)
    (N : ∀ i, SimplicialComplex ℝ (E i)) (hN : ∀ i, (N i).faces.Finite)
    (HB : ∀ i, (N i).space ≃ₜ S i) (c : ∀ i, E i × ℝ → X)
    (hc : ∀ i, e5 e (c i) ((N i).space ×ˢ Icc (-1 : ℝ) 1))
    (hi : ∀ i, Topology.IsEmbedding
      (fun z : ((N i).space ×ˢ Icc (-1 : ℝ) 1 : Set (E i × ℝ)) => c i z))
    (hcenter : ∀ i (x : (N i).space), c i ((x : E i), 0) = HB i x)
    (ε : κ → ℝ) (hε : ∀ i, 0 < ε i) (hεle : ∀ i, ε i ≤ 1)
    (hopen : ∀ i, IsOpen (c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))))
    (lU : ∀ i, c i '' ((N i).space ×ˢ Icc (-ε i) (ε i)) ⊆ interior R)
    (hdis : Pairwise fun i j => Disjoint
      (c i '' ((N i).space ×ˢ Icc (-ε i) (ε i)))
      (c j '' ((N j).space ×ˢ Icc (-ε j) (ε j))))
    (B : κ × Bool → Set X) (H : ∀ b, S b.1 ≃ₜ B b)
    (sB : ∀ b, oG e (B b))
    (hH : ∀ b (x : S b.1), (H b x : X) =
      c b.1 (((HB b.1).symm x : E b.1), if b.2 then ε b.1 else -ε b.1))
    (avM : Pairwise fun b d => Disjoint (B b) (B d))
    (hPL : j3 e (R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))))
    (cW : frontier (R \ ⋃ i, c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))) =
      frontier R ∪ ⋃ b, B b) :
    ∃ d : aA6 e R κ,
      d.spheres = S ∧ d.collar = (fun i => c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))) ∧
      d.ports = B ∧ HEq d.dHF H := by
  classical
  let O : κ → Set X := fun i => c i '' ((N i).space ×ˢ Ioo (-ε i) (ε i))
  have hcompact (i : κ) : Qd (N i).space := (N i).adC (hN i)
  have hclosure (i : κ) : closure (O i) = c i '' ((N i).space ×ˢ Icc (-ε i) (ε i)) :=
    (hc i).continuousOn.eBr (hcompact i) (hε i) (hεle i)
  have qL9 (i : κ) : closure (O i) ⊆ interior R := (hclosure i).subset.trans (lU i)
  have qMa : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)) := by
    intro i j hij
    rw [hclosure i, hclosure j]
    exact hdis hij
  have hzero (i : κ) : S i = c i '' ((N i).space ×ˢ ({0} : Set ℝ)) := by
    apply Subset.antisymm
    · intro x hx
      let z := (HB i).symm ⟨x, hx⟩
      exact ⟨((z : E i), 0), ⟨z.property, rfl⟩,
        (hcenter i z).trans (congrArg Subtype.val ((HB i).apply_symm_apply ⟨x, hx⟩))⟩
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      rw [ht0, hcenter i ⟨z, hz⟩]
      exact (HB i ⟨z, hz⟩).property
  have hinj (i : κ) : InjOn (c i) ((N i).space ×ˢ Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((hi i).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have bJL (i : κ) : ∃ W : (S i × unitInterval) ≃ₜ closure (O i),
      (∀ z, (W z : X) = c i (((HB i).symm z.1 : E i), (2 * (z.2 : ℝ) - 1) * ε i)) ∧
      (∀ z, (W z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ z, (W z : X) ∈ S i ↔ (z.2 : ℝ) = 1/2) ∧ S i ⊆ closure (O i) := by
    obtain ⟨W, hW, hWo, hWs, hSc⟩ := qL3
      (hcompact i) (c i) (hc i).continuousOn (hinj i) (hε i) (hεle i) (hzero i)
    exact ⟨((HB i).symm.prodCongr (Homeomorph.refl unitInterval)).trans W,
      fun z => hW _, fun z => hWo _, fun z => hWs _, hSc⟩
  choose W hW hWo hWs hSc using bJL
  have a8c (b : κ × Bool) : B b = c b.1 '' ((N b.1).space ×ˢ
      ({if b.2 then ε b.1 else -ε b.1} : Set ℝ)) := by
    apply Subset.antisymm
    · intro x hx
      let z := (H b).symm ⟨x, hx⟩
      exact ⟨(((HB b.1).symm z : E b.1), if b.2 then ε b.1 else -ε b.1),
        ⟨((HB b.1).symm z).property, rfl⟩,
        (hH b z).symm.trans (congrArg Subtype.val ((H b).apply_symm_apply ⟨x, hx⟩))⟩
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      have ht' : t = if b.2 then ε b.1 else -ε b.1 := ht
      have hv := hH b (HB b.1 ⟨z, hz⟩)
      rw [(HB b.1).symm_apply_apply] at hv
      rw [ht', ← hv]
      exact (H b (HB b.1 ⟨z, hz⟩)).property
  have gQN (i : κ) : frontier (O i) = B (i, false) ∪ B (i, true) := by
    rw [a8c, a8c]
    exact (hi i).iL3 (hcompact i) (hε i) (hεle i) (hopen i)
  obtain ⟨hQ, _, _, kS, _⟩ := cU4 hR hopen qL9 qMa
  have bLN (b : κ × Bool) : B b ⊆ closure (O b.1) := by
    intro x hx
    apply frontier_subset_closure ((gQN b.1).symm.subset _)
    rcases b with ⟨i, b⟩
    cases b
    · exact Or.inl hx
    · exact Or.inr hx
  have j6 (i : κ) (x : S i) :
      (W i (x, 0) : X) = H (i, false) x ∧ (W i (x, 1) : X) = H (i, true) x := by
    constructor <;> rw [hW, hH] <;> norm_num
  have hmid (i : κ) (x : S i) :
      (W i (x, ⟨(1/2 : ℝ), by norm_num⟩) : X) = x := by
    rw [hW]
    norm_num only [zero_mul]
    rw [hcenter]
    exact congrArg Subtype.val ((HB i).apply_symm_apply x)
  refine ⟨{
    spheres := S
    dHG := sS
    fsC := aam2
    fsB := aP4
    collar := O
    product := W
    dXo := hopen
    cwh := qL9
    dXn := qMa
    dfU := hWo
    dXp := hWs
    dsZ := hSc
    ports := B
    dHF := H
    bDP := sB
    cU3 := avM
    ciG := bLN
    dHH := fun i => (kS i).trans (gQN i)
    endpoints := j6
    center := hmid
    dfT := hQ
    b2Y := hPL
    cLv := cW }, rfl, rfl, rfl, ?_⟩
  rfl
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem qNK
    {ι κ α ν : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L]
    {e : α → Qa (lY ι κ L) V3}
    (S : ν → Set (lY ι κ L))
    (s : ∀ i, oG e (S i))
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : ∀ i, S i ⊆ interior (p7 ι κ L))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ Q : ν → Set (lY ι κ L),
      (∀ i, Qd (Q i)) ∧ (∀ i, frontier (Q i) = S i) ∧
      (∀ i, aPk V3 (Q i) (S i)) ∧
      (∀ i, j3 e (Q i)) ∧
      (∀ i, Q i ⊆ interior (p7 ι κ L)) ∧
      (∀ i j, Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i) ∧
      ∃ t : Finset ν, Pairwise (fun i j : t => Disjoint (Q i) (Q j)) ∧
        (∀ i, ∃ j : t, Q i ⊆ Q j) ∧
        (⋃ j : t, Q j) = ⋃ i, Q i ∧
        (⋃ j : t, interior (Q j)) = ⋃ i, interior (Q i) ∧
        ∀ i, i ∉ t → ∃ j : t, Q i ⊆ interior (Q j) := by
  classical
  choose Q hQ cW hball lU U hU hUc hcompact hUf aoW ev8 using
    fun i => (s i).qNL L he hdim (hSR i)
  let V := (ι → ℝ) × (κ → ℝ)
  have e0l : Module.finrank ℝ V = 3 := by
    simpa only [V,Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] using hdim
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    rw [e0l]
    norm_num)
  let p : V →+ lY ι κ L :=
    (AddMonoidHom.id (ι → ℝ)).prodMap (QuotientAddGroup.mk' L.toAddSubgroup)
  have hQp (i : ν) : Q i = p '' closure (U i) := aoW i
  have hSp (i : ν) : S i = p '' frontier (U i) := ev8 i
  have aF5 (i j : ν) : Disjoint (Q i) (Q j) ∨ Q i ⊆ Q j ∨ Q j ⊆ Q i := by
    by_cases hij : i = j
    · exact Or.inr (Or.inl (hij ▸ subset_rfl))
    have aKY : Disjoint (p '' frontier (U i)) (p '' frontier (U j)) := by
      rw [← hSp i,← hSp j]
      exact hdis hij
    have h := aaqQ p (hU i) (hU j)
      ((hcompact i).isBounded.subset subset_closure)
      ((hcompact j).isBounded.subset subset_closure) (hUc i) (hUc j) (hUf i) (hUf j) aKY
    rwa [← hQp i,← hQp j] at h
  have lE5 (i : ν) : (frontier (Q i)).Nonempty := by
    rw [cW i]
    obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (E := V3) (x := 0) |>.mpr
      (show (0 : ℝ) ≤ 1 by norm_num)
    exact ⟨(s i).parametrization ⟨x,hx⟩,((s i).parametrization ⟨x,hx⟩).property⟩
  have iMc : Pairwise fun i j => Disjoint (frontier (Q i)) (frontier (Q j)) := by
    simpa only [cW] using hdis
  refine ⟨Q,hQ,cW,hball,?_,lU,aF5,?_⟩
  · intro i
    exact (s i).iMU (hQ i) (cW i) (hball i) he.compatible he.cover
  · exact aaqR Q lE5 iMc aF5
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
namespace aA6
variable {X α κ : Type*} [Qb X]
  {e : α → Qa X V3} {R : Set X}
  (c : aA6 e R κ)
theorem f51 (b : κ × Bool) : c.ports b ⊆ c.carrier := by
  intro x hx
  apply c.b2Y.closed.frontier_subset
  rw [c.cLv]
  exact Or.inr (mem_iUnion.mpr ⟨b,hx⟩)
theorem aaq7 (i : κ) : IsConnected (c.collar i) := by
  have : ConnectedSpace (c.spheres i) :=
    isConnected_iff_connectedSpace.mp (c.dHG i).isConnected
  have hsource : IsConnected ((univ : Set (c.spheres i)) ×ˢ
      Ioo (0 : unitInterval) 1) := isConnected_univ.prod (isConnected_Ioo zero_lt_one)
  have himage : (fun z => (c.product i z : X)) ''
      ((univ : Set (c.spheres i)) ×ˢ Ioo (0 : unitInterval) 1) = c.collar i := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (c.dfU i z).mpr hz.2
    · intro hx
      obtain ⟨z,hz⟩ := (c.product i).surjective ⟨x,subset_closure hx⟩
      have hv : (c.product i z : X) = x := congrArg Subtype.val hz
      refine ⟨z,⟨mem_univ _,?_⟩,hv⟩
      exact (c.dfU i z).mp (hv.symm ▸ hx)
  rw [← himage]
  exact hsource.image _ (continuous_subtype_val.comp (c.product i).continuous).continuousOn
theorem qNR (i : κ) :
    frontier (c.collar i) = c.ports (i,false) ∪ c.ports (i,true) := by
  rw [← c.dHH i]
  ext x
  constructor
  · intro hx
    refine ⟨hx.1,⟨interior_subset (c.cwh i hx.1),?_⟩⟩
    intro hall
    obtain ⟨j,hj⟩ := mem_iUnion.mp hall
    by_cases hij : i = j
    · subst j
      exact hx.2 ((c.dXo i).interior_eq.symm ▸ hj)
    · exact disjoint_left.mp (c.dXn hij) hx.1 (subset_closure hj)
  · rintro ⟨hx,hR,hnot⟩
    exact ⟨hx,fun hi => hnot (mem_iUnion.mpr ⟨i,interior_subset hi⟩)⟩
theorem aaq8 (i : κ) :
    Disjoint (frontier R ∪ ⋃ b,c.ports b) (c.collar i) := by
  apply disjoint_left.mpr
  intro x hx hxi
  rcases hx with hx | hx
  · exact hx.2 (c.cwh i (subset_closure hxi))
  · obtain ⟨b,hb⟩ := mem_iUnion.mp hx
    exact (c.f51 b hb).2 (mem_iUnion.mpr ⟨i,hxi⟩)
theorem qNS {A : Set X}
    (hA : j3 e A) (hAc : IsConnected A)
    (cW : frontier A ⊆ frontier R ∪ ⋃ b,c.ports b)
    (bwI : ∀ b,c.ports b ⊆ frontier A ∨ Disjoint (c.ports b) A)
    (i : κ) : Disjoint A (c.collar i) ∨ A = closure (c.collar i) := by
  by_cases hdis : Disjoint A (c.collar i)
  · exact Or.inl hdis
  right
  obtain ⟨x,hxA,xQ⟩ := not_disjoint_iff.mp hdis
  have kO : Disjoint (frontier A) (c.collar i) :=
    (c.aaq8 i).mono_left cW
  have aga : x ∈ interior A := by
    by_contra hn
    exact disjoint_left.mp kO ⟨subset_closure hxA,hn⟩ xQ
  have hOA : c.collar i ⊆ interior A :=
    (c.aaq7 i).isPreconnected.aTT
      isOpen_interior (kO.mono_left frontier_interior_subset) ⟨x,xQ,aga⟩
  have ctP : closure (c.collar i) ⊆ A := by
    simpa only [hA.aJn] using closure_mono hOA
  have bza (b : Bool) : c.ports (i,b) ⊆ frontier A := by
    rcases bwI (i,b) with h | h
    · exact h
    · obtain ⟨y,hy⟩ := (c.bDP (i,b)).isConnected.nonempty
      exact (disjoint_left.mp h hy (ctP (c.ciG (i,b) hy))).elim
  have fft : frontier (c.collar i) ⊆ frontier A := by
    rw [c.qNR]
    exact union_subset (bza false) (bza true)
  have hAO : interior A ⊆ c.collar i :=
    (hA.cDZ hAc).isPreconnected.aTT
      (c.dXo i)
      (disjoint_left.mpr fun y hy hya => (fft hy).2 hya) ⟨x,aga,xQ⟩
  exact subset_antisymm (hA.aJn ▸ closure_mono hAO) ctP
theorem aaq9 {A : Set X}
    (hA : j3 e A) (hAc : IsConnected A) (hAR : A ⊆ R)
    (cW : frontier A ⊆ frontier R ∪ ⋃ b,c.ports b)
    (bwI : ∀ b,c.ports b ⊆ frontier A ∨ Disjoint (c.ports b) A)
    (fq : frontier R ⊆ A) (hne : (frontier R).Nonempty) :
    A ⊆ c.carrier := by
  intro x hx
  refine ⟨hAR hx,?_⟩
  intro hall
  obtain ⟨i,hi⟩ := mem_iUnion.mp hall
  rcases c.qNS hA hAc cW bwI i with hd | heq
  · exact disjoint_left.mp hd hx hi
  · obtain ⟨y,hy⟩ := hne
    exact hy.2 (c.cwh i (heq ▸ fq hy))
theorem qNU {A : Set X}
    (hA : j3 e A) (hAc : IsConnected A) (hAC : A ⊆ c.carrier)
    (cW : frontier A ⊆ frontier R ∪ ⋃ b,c.ports b)
    {x : X} (hx : x ∈ A) : connectedComponentIn c.carrier x = A := by
  have arA : frontier A ⊆ frontier c.carrier := by
    simpa only [carrier,c.cLv] using cW
  have hopen : IsOpen ((Subtype.val : c.carrier → X) ⁻¹' A) := by
    change IsOpen ((Subtype.val : {x : X // x ∈ R \ ⋃ i,c.collar i} → X) ⁻¹' A)
    simpa only [sdiff_empty] using
      c.b2Y.gQI hA.aJn
        hAC isClosed_empty (arA.trans subset_union_left)
  have hclopen : IsClopen ((Subtype.val : c.carrier → X) ⁻¹' A) :=
    ⟨hA.closed.preimage continuous_subtype_val,hopen⟩
  apply subset_antisymm
  · rw [connectedComponentIn_eq_image (hAC hx)]
    rintro y ⟨z,hz,rfl⟩
    exact hclopen.connectedComponent_subset hx hz
  · exact hAc.isPreconnected.subset_connectedComponentIn hx hAC
theorem qNT
    (Q : κ × Bool → Set X) (t : Finset (κ × Bool))
    (bQI : ∀ b,frontier (Q b) = c.ports b)
    (cD8 : ∀ b,b ∉ t → ∃ d : t,Q b ⊆ interior (Q d))
    (bkB : frontier (R \ ⋃ d : t,interior (Q d)) =
      frontier R ∪ ⋃ d : t,c.ports d) :
    ∀ b,c.ports b ⊆ frontier (R \ ⋃ d : t,interior (Q d)) ∨
      Disjoint (c.ports b) (R \ ⋃ d : t,interior (Q d)) := by
  intro b
  by_cases hb : b ∈ t
  · left
    rw [bkB]
    exact fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨b,hb⟩,hx⟩)
  · right
    obtain ⟨d,hd⟩ := cD8 b hb
    apply disjoint_left.mpr
    intro x hx hxA
    have an3 : x ∈ closure (Q b) := frontier_subset_closure (bQI b ▸ hx)
    have hnot : x ∉ interior (Q d) := fun h => hxA.2 (mem_iUnion.mpr ⟨d,h⟩)
    have hclosure : closure (Q b) ⊆ closure (interior (Q d)) := closure_mono hd
    have ag8 : x ∈ frontier (Q d) :=
      ⟨(closure_mono interior_subset) (hclosure an3),hnot⟩
    have hbd : b ≠ (d : κ × Bool) := fun heq => hb (heq ▸ d.property)
    exact disjoint_left.mp (c.cU3 hbd) hx (bQI d ▸ ag8)
theorem qNQ
    (Q : κ × Bool → Set X) (t : Finset (κ × Bool))
    (bQI : ∀ b,frontier (Q b) = c.ports b)
    (cD8 : ∀ b,b ∉ t → ∃ d : t,Q b ⊆ interior (Q d))
    (bkB : frontier (R \ ⋃ d : t,interior (Q d)) =
      frontier R ∪ ⋃ d : t,c.ports d)
    (hA : j3 e (R \ ⋃ d : t,interior (Q d)))
    (hAc : IsConnected (R \ ⋃ d : t,interior (Q d)))
    (fq : frontier R ⊆ R \ ⋃ d : t,interior (Q d))
    (hne : (frontier R).Nonempty) :
    (R \ ⋃ d : t,interior (Q d)) ⊆ c.carrier ∧
      ∀ x ∈ R \ ⋃ d : t,interior (Q d),
        connectedComponentIn c.carrier x = R \ ⋃ d : t,interior (Q d) := by
  have cW : frontier (R \ ⋃ d : t,interior (Q d)) ⊆
      frontier R ∪ ⋃ b,c.ports b := by
    rw [bkB]
    exact union_subset_union_right _ (iUnion_subset fun d => subset_iUnion _ (d : κ × Bool))
  have hAC := c.aaq9
    hA hAc sdiff_subset cW (c.qNT Q t bQI cD8 bkB)
    fq hne
  exact ⟨hAC,fun _ hx => c.qNU hA hAc hAC cW hx⟩
end aA6
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.cc0
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem aaFa
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X}
    (M : cc0 e R) :
    ∃ (D : Set (M.vertices → ℝ × V3)) (H : M.complex.space ≃ₜ D),
      H.f8 ∧ D ⊆ M.complex.space ∧ Disjoint D M.boundary.space ∧
      D = M.complex.space \ M.collar '' (M.aeM.space ×ˢ Ico (0 : ℝ) (1/2)) ∧
      ∀ (B S : Set X), adW e B S → B ⊆ R →
        S ⊆ (fun z => (M.inverse z : X)) '' D →
        B ⊆ (fun z => (M.inverse z : X)) '' D := by
  classical
  obtain ⟨D,H,hH,hDK,hval,hfix,aSe⟩ :=
    dO.keT M.complex M.aeM M.finite
      M.mJX M.collar M.iOZ M.dck M.d8f M.bMk
  have hDA : Disjoint D M.boundary.space := by
    apply disjoint_left.mpr
    intro y hyD hyA
    obtain ⟨x,hx⟩ := M.eCi.surjective ⟨y,hyA⟩
    have hc : M.collar ((x : M.eCj → ℝ × V3),0) = y :=
      (M.cUP x).trans (congrArg Subtype.val hx)
    have ht := (aSe _ ⟨x.property,le_rfl,zero_le_one⟩).mp (hc.symm ▸ hyD)
    norm_num at ht
  have qTv : D = M.complex.space \
      M.collar '' (M.aeM.space ×ˢ Ico (0 : ℝ) (1/2)) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨hDK hx,?_⟩
      rintro ⟨z,hz,rfl⟩
      exact not_le_of_gt hz.2.2 ((aSe z ⟨hz.1,hz.2.1,by linarith [hz.2.2]⟩).mp hx)
    · intro x hx
      by_cases hc : x ∈ M.collar '' (M.aeM.space ×ˢ Ico (0 : ℝ) 1)
      · obtain ⟨z,hz,rfl⟩ := hc
        apply (aSe z ⟨hz.1,hz.2.1,hz.2.2.le⟩).mpr
        by_contra hn
        exact hx.2 ⟨z,⟨hz.1,hz.2.1,lt_of_not_ge hn⟩,rfl⟩
      · have heq : (H ⟨x,hx.1⟩ : M.vertices → ℝ × V3) = x := hfix ⟨x,hx.1⟩ hc
        exact heq ▸ (H ⟨x,hx.1⟩).property
  let g := fun z => (M.inverse z : X)
  have hgi : InjOn g M.complex.space := by
    intro x hx y hy hxy
    have hh : M.homeomorph.symm ⟨x,hx⟩ = M.homeomorph.symm ⟨y,hy⟩ :=
      Subtype.ext ((M.inverse_eq ⟨x,hx⟩).symm.trans (hxy.trans (M.inverse_eq ⟨y,hy⟩)))
    exact congrArg Subtype.val (M.homeomorph.symm.injective hh)
  have lP : g '' D ⊆ interior R := by
    rintro _ ⟨z,hz,rfl⟩
    have hnot : g z ∉ frontier R := fun h => disjoint_left.mp hDA hz
      ((M.aBy z (hDK hz)).mp h)
    by_contra hn
    exact hnot ⟨subset_closure (M.inverse z).property,hn⟩
  refine ⟨D,H,hH,hDK,hDA,qTv,?_⟩
  intro B S b hBR hS x hx
  have hBint := b.subset_interior hBR (hS.trans lP)
  by_contra hn
  let z := M.coordinates x
  have hzK : z ∈ M.complex.space := M.gSb (hBR hx)
  have aB0 : g z = x := M.iOE x (hBR hx)
  have bi6 : z ∉ D := fun hz => hn ⟨z,hz,aB0⟩
  have iyx : z ∈ M.collar '' (M.aeM.space ×ˢ Ico (0 : ℝ) (1/2)) := by
    by_contra hz
    exact bi6 (qTv.symm ▸ ⟨hzK,hz⟩)
  obtain ⟨p,hp,hpz⟩ := iyx
  let C := (fun t : ℝ => g (M.collar (p.1,t))) '' Icc 0 p.2
  have hsub (t : ℝ) (ht : t ∈ Icc 0 p.2) : (p.1,t) ∈ M.aeM.space ×ˢ I :=
    ⟨hp.1,ht.1,by linarith [ht.2,hp.2.2]⟩
  have hcont : ContinuousOn (fun t : ℝ => g (M.collar (p.1,t))) (Icc 0 p.2) :=
    M.iOD.continuousOn.comp
      (M.iOZ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsub)
      (fun t ht => M.d8f (hsub t ht))
  have hconn : IsPreconnected C := (convex_Icc (0 : ℝ) p.2).isPreconnected.image _ hcont
  have kO : Disjoint C (frontier B) := by
    apply disjoint_left.mpr
    rintro y ⟨t,ht,rfl⟩ hy
    rw [b.frontier_eq] at hy
    obtain ⟨w,hw,heq⟩ := hS hy
    have heq' : w = M.collar (p.1,t) := hgi (hDK hw) (M.d8f (hsub t ht)) heq
    have ht' := (aSe (p.1,t) (hsub t ht)).mp (heq' ▸ hw)
    dsimp at ht'
    linarith [ht.2,hp.2.2]
  have hxC : x ∈ C := ⟨p.2,⟨hp.2.1,le_rfl⟩,by change g (M.collar p) = x; rw [hpz]; exact aB0⟩
  have cac : g (M.collar (p.1,0)) ∈ C := ⟨0,⟨le_rfl,hp.2.1⟩,rfl⟩
  have aaHy : g (M.collar (p.1,0)) ∈ frontier R := by
    apply (M.aBy _ (M.d8f (hsub 0 ⟨le_rfl,hp.2.1⟩))).mpr
    rw [M.cUP ⟨p.1,hp.1⟩]
    exact (M.eCi ⟨p.1,hp.1⟩).property
  rcases e1f b.isCompact.isClosed hconn kO with hi | ho
  · exact aaHy.2 (hBint (interior_subset (hi cac)))
  · exact ho hxC hx
end PoincareMT.aY.cc0
end
section
set_option maxHeartbeats 800000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.aaEL
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R E S : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hE : Qd E) (heE : j3 e E)
    (hne : E.Nonempty) (pole : X) (bdt : pole ∈ S) (mI7 : pole ∉ E) :
    ∃ (Q : Qa X V3) (K B : SimplicialComplex ℝ V3),
      K.faces.Finite ∧ B ≤ K ∧ B.faces.Finite ∧
      K.space ⊆ Q.target ∩ {z | z 2 = 0} ∧
      S ∩ E ⊆ Q.source ∧ Q.source ⊆ interior R ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      (∀ x ∈ Q.source, x ∈ S ↔ Q x 2 = 0) ∧
      e5 e Q.symm K.space ∧ InjOn Q.symm K.space ∧
      Q.symm '' K.space = S ∩ E ∧ Q.symm '' B.space = S ∩ frontier E ∧
      ∀ z ∈ K.space, Q.symm z ∈ frontier E ↔ z ∈ B.space := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have hS : Qd S := isCompact_iff_compactSpace.mpr s.parametrization.compactSpace
  have hSE : Qd (S ∩ E) := hS.inter hE
  obtain ⟨Q, eCc, hQR, hQ, hQS, hQt⟩ :=
    s.qRK hR he hSR hSE inter_subset_left
      pole bdt (fun h => mI7 h.2)
  have hQE : Qd (Q '' (S ∩ E)) :=
    hSE.image_of_continuousOn (Q.continuousOn.mono eCc)
  have aaEM : Q '' (S ∩ E) ⊆ ball (0 : V3) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hQt ▸ Q.map_source (eCc hx)
  obtain ⟨r, ⟨hr, hr1⟩, hQr⟩ := exists_pos_lt_subset_ball zero_lt_one hQE.isClosed aaEM
  obtain ⟨J, hJ, hJs⟩ := SimplicialComplex.eBB (0 : V3) hr.le
  have hJQ : J.space ⊆ Q.target := by rw [hJs, hQt]; exact closedBall_subset_ball hr1
  have hQJ : Q '' (S ∩ E) ⊆ J.space := hJs.symm ▸ hQr.trans ball_subset_closedBall
  obtain ⟨t, F, C, A, H, hFc, hF, hC, hAC, hA, hCs, hAs, hHF, _, r8⟩ :=
    OpenPartialHomeomorph.dXB e heE.compatible heE.cover hE heE.halfspace
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨g, _, hg, abw⟩ := c4w
    e C hC H F subset_rfl ⟨x0, hx0⟩ hHF r8
  have hgC : (fun z => (g z : X)) '' C.space = E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (g z).property
    · intro hx
      refine ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, ?_⟩
      change (g (H ⟨x, hx⟩) : X) = x
      rw [hg (H ⟨x, hx⟩), H.symm_apply_apply]
  have hgA : (fun z => (g z : X)) '' A.space = frontier E := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hAs.subset hz
      have hyE := heE.closed.frontier_subset hy
      have hzH : (⟨z, SimplicialComplex.zV hAC hz⟩ : C.space) = H ⟨y, hyE⟩ :=
        Subtype.ext (hyz.symm.trans (hHF ⟨y, hyE⟩).symm)
      change (g z : X) ∈ frontier E
      rw [hg ⟨z, SimplicialComplex.zV hAC hz⟩, hzH, H.symm_apply_apply]
      exact hy
    · intro hx
      have hxE := heE.closed.frontier_subset hx
      refine ⟨H ⟨x, hxE⟩, ?_, ?_⟩
      · rw [hHF]; exact hAs.symm.subset ⟨x, hx, rfl⟩
      · change (g (H ⟨x, hxE⟩) : X) = x
        rw [hg (H ⟨x, hxE⟩), H.symm_apply_apply]
  obtain ⟨P, hP, hPs⟩ := abw.gRM C hC Q hQ J hJ hJQ
  obtain ⟨T, hT, hTs⟩ := (abw.restrict_finite A hA (SimplicialComplex.zV hAC)).gRM
    A hA Q hQ J hJ hJQ
  rw [hgC] at hPs
  rw [hgA] at hTs
  let height : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
  have kes : fF height P.space :=
    ⟨P, hP, rfl, P.wY height⟩
  have aaEN : fF height T.space :=
    ⟨T, hT, rfl, T.wY height⟩
  obtain ⟨K0, hK0, aGr⟩ := kes.mI8 0
  obtain ⟨B0, hB0, bQJ⟩ := aaEN.mI8 0
  have hKT : K0.space ⊆ Q.target := fun z hz => hJQ ((hPs.subset (aGr.subset hz).1).2)
  have hBT : B0.space ⊆ Q.target := fun z hz => hJQ ((hTs.subset (bQJ.subset hz).1).2)
  have bn3 : K0.space = Q '' (S ∩ E) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, ⟨hxE, hxQ⟩, rfl⟩, _⟩ := hPs.subset (aGr.subset hz).1
      exact ⟨x, ⟨(hQS x hxQ).mpr (aGr.subset hz).2, hxE⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      apply aGr.symm.subset
      exact ⟨hPs.symm.subset ⟨⟨x, ⟨hx.2, eCc hx⟩, rfl⟩, hQJ ⟨x, hx, rfl⟩⟩,
        (hQS x (eCc hx)).mp hx.1⟩
  have a8c : B0.space = Q '' (S ∩ frontier E) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, ⟨hxE, hxQ⟩, rfl⟩, _⟩ := hTs.subset (bQJ.subset hz).1
      exact ⟨x, ⟨(hQS x hxQ).mpr (bQJ.subset hz).2, hxE⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have hxE : x ∈ S ∩ E := ⟨hx.1, heE.closed.frontier_subset hx.2⟩
      apply bQJ.symm.subset
      exact ⟨hTs.symm.subset ⟨⟨x, ⟨hx.2, eCc hxE⟩, rfl⟩, hQJ ⟨x, hxE, rfl⟩⟩,
        (hQS x (eCc hxE)).mp hx.1⟩
  have hBK : B0.space ⊆ K0.space := by
    rw [a8c, bn3]
    exact image_mono (inter_subset_inter_right _ heE.closed.frontier_subset)
  obtain ⟨K, B, hK, hKK, gSa, hBs⟩ :=
    K0.eCd B0 hK0 hB0 hBK
  have hKs : K.space = Q '' (S ∩ E) := hKK.aaN.trans bn3
  have hBs' : B.space = Q '' (S ∩ frontier E) := hBs.trans a8c
  have hKQ : K.space ⊆ Q.target := hKK.aaN ▸ hKT
  have hPL : e5 e Q.symm K.space :=
    iOw e he.cover Q (fun i => by
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using (jz V3).symm (hQ i)) K hK
      ⟨K, hK, rfl, K.wY (ContinuousAffineMap.id ℝ V3)⟩ hKQ
  have wL (Z : Set X) (hZ : Z ⊆ S ∩ E) : Q.symm '' (Q '' Z) = Z := by
    rw [image_image]
    exact image_congr (fun x hx => Q.left_inv (eCc (hZ hx))) |>.trans (image_id Z)
  refine ⟨Q, K, B, hK, gSa, hK.subset gSa, ?_, eCc, hQR, hQ, hQS,
    hPL, Q.symm.injOn.mono hKQ, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨hKQ hz, (aGr.subset (hKK.aaN.subset hz)).2⟩
  · rw [hKs]; exact wL _ subset_rfl
  · rw [hBs']; exact wL _ (inter_subset_inter_right _ heE.closed.frontier_subset)
  · intro z hz
    constructor
    · intro hf
      apply hBs'.symm.subset
      have hzS : Q.symm z ∈ S := by
        obtain ⟨x, hx, hxz⟩ := hKs.subset hz
        rw [← hxz, Q.left_inv (eCc hx)]
        exact hx.1
      exact ⟨Q.symm z, ⟨hzS, hf⟩, Q.right_inv (hKQ hz)⟩
    · intro hzB
      obtain ⟨x, hx, hxz⟩ := hBs'.subset hzB
      rw [← hxz, Q.left_inv (eCc ⟨hx.1, heE.closed.frontier_subset hx.2⟩)]
      exact hx.2
private noncomputable def iOx : (ℝ × ℝ) →ᴬ[ℝ] V3 :=
  (ContinuousLinearMap.pi (fun i : Fin 3 =>
    if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ
      else if i = 1 then ContinuousLinearMap.snd ℝ ℝ ℝ else 0)).toContinuousAffineMap
private noncomputable def iOy : V3 →ᴬ[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.proj (0 : Fin 3)).prod
    (ContinuousLinearMap.proj (1 : Fin 3))).toContinuousAffineMap
private theorem qSr (x : ℝ × ℝ) :
    iOy (iOx x) = x := by
  ext <;> simp [iOy, iOx]
private theorem aaEO {x : V3} (hx : x 2 = 0) :
    iOx (iOy x) = x := by
  ext i
  fin_cases i <;> simp [iOy, iOx, hx]
theorem oG.aaEP
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R E S : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hE : Qd E) (heE : j3 e E)
    (hne : E.Nonempty) (pole : X) (bdt : pole ∈ S) (mI7 : pole ∉ E) :
    ∃ (K B : SimplicialComplex ℝ (ℝ × ℝ)) (p : (ℝ × ℝ) → X),
      K.faces.Finite ∧ B ≤ K ∧ B.faces.Finite ∧
      e5 e p K.space ∧ InjOn p K.space ∧
      p '' K.space = S ∩ E ∧ p '' B.space = S ∩ frontier E ∧
      ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B.space := by
  obtain ⟨Q, C, A, hC, hAC, hA, hCT, hSQ, hQR, hQ, hQS, hQC, hQi,
    hCS, hAS, kZ⟩ := s.aaEL hR he hSR hE heE hne pole bdt mI7
  let pr := iOy
  let inc := iOx
  have hi (x : V3) (hx : x ∈ C.space) : inc (pr x) = x :=
    aaEO (hCT hx).2
  obtain ⟨K0, hK0, aGr, _⟩ := (C.wY pr).a9z hC
  obtain ⟨B0, hB0, bQJ, _⟩ := (A.wY pr).a9z hA
  have dty : B0.space ⊆ K0.space := by
    rw [bQJ, aGr]
    exact image_mono (SimplicialComplex.zV hAC)
  obtain ⟨K, B, hK, hKK, hBK, hBs⟩ :=
    K0.eCd B0 hK0 hB0 dty
  have hKs : K.space = pr '' C.space := hKK.aaN.trans aGr
  have hBs' : B.space = pr '' A.space := hBs.trans bQJ
  have hinc (x : ℝ × ℝ) (hx : x ∈ K.space) : inc x ∈ C.space := by
    obtain ⟨y, hy, rfl⟩ := hKs.subset hx
    rwa [hi y hy]
  have fts : MapsTo inc K.space Q.target := fun x hx => (hCT (hinc x hx)).1
  let p : (ℝ × ℝ) → X := Q.symm ∘ inc
  have hp : e5 e p K.space :=
    iOw e he.cover Q (fun i => by
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using (jz V3).symm (hQ i)) K hK
      ⟨K, hK, rfl, K.wY inc⟩ fts
  have hpi : InjOn p K.space := by
    intro x hx y hy hxy
    have hh := Q.symm.injOn (fts hx) (fts hy) hxy
    have hh' := congrArg pr hh
    simpa only [pr, inc, qSr] using hh'
  have himage (Z : Set V3) (hZ : Z ⊆ C.space) : p '' (pr '' Z) = Q.symm '' Z := by
    rw [image_image]
    exact image_congr (fun x hx => congrArg Q.symm (hi x (hZ hx)))
  refine ⟨K, B, p, hK, hBK, hK.subset hBK, hp, hpi, ?_, ?_, ?_⟩
  · rw [hKs, himage _ subset_rfl, hCS]
  · rw [hBs', himage _ (SimplicialComplex.zV hAC), hAS]
  · intro x hx
    change Q.symm (inc x) ∈ frontier E ↔ x ∈ B.space
    rw [kZ _ (hinc x hx), hBs']
    constructor
    · intro h
      exact ⟨inc x, h, qSr x⟩
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy, hi y (SimplicialComplex.zV hAC hy)]
      exact hy
theorem oG.aaEQ
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R E S : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hE : Qd E) (heE : j3 e E)
    (hne : E.Nonempty) :
    S ⊆ E ∨ ∃ (K B : SimplicialComplex ℝ (ℝ × ℝ)) (p : (ℝ × ℝ) → X),
      K.faces.Finite ∧ B ≤ K ∧ B.faces.Finite ∧
      e5 e p K.space ∧ InjOn p K.space ∧
      p '' K.space = S ∩ E ∧ p '' B.space = S ∩ frontier E ∧
      ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B.space := by
  by_cases hSE : S ⊆ E
  · exact Or.inl hSE
  · obtain ⟨pole, hpS, hpE⟩ := Set.not_subset.mp hSE
    exact Or.inr (s.aaEP hR he hSR hE heE hne pole hpS hpE)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
theorem oG.aaGG
    {X α κ : Type*} [MetricSpace X] [Fintype κ]
    {e : α → Qa X V3} {S : Set X}
    (s : oG e S)
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] (hk : Fintype.card κ = 2)
    {A qA W0 : Set P2} {f : P2 → X}
    (hA : c8 P2 A qA)
    (hf : ContinuousOn f A) (hfi : InjOn f A)
    (hWA : W0 ⊆ A) (hW : IsConnected W0) (kS : f '' A ∩ S = f '' W0)
    (q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup))
    {End B : Set X} (aFL : Qd End)
    (F : C(End,(κ → ℝ) ⧸ L.toAddSubgroup)) (hFi : Function.Injective F)
    (dgv : F.Homotopic (q.comp ⟨Subtype.val,continuous_subtype_val⟩))
    (dbD : range F = ((QuotientAddGroup.mk : (κ → ℝ) → (κ → ℝ) ⧸ L.toAddSubgroup) ''
      ball 0 (3/4))ᶜ)
    (H : (CY × unitInterval) ≃ₜ B) (hBE : B ⊆ End)
    (v : C(CY,κ → ℝ)) (hvn : ∀ y, ‖v y‖ = (3/2 : ℝ))
    (hFB : ∀ z, F ⟨H z,hBE (H z).property⟩ =
      QuotientAddGroup.mk ((1 - (z.2 : ℝ)/2) • v z.1))
    {U : Set P2} {a b c d : P2} (hU : c8 ℝ U {a,b})
    (hab : a ≠ b) (hUA : U ⊆ A) (hUE : f '' U ⊆ End)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P) (hc : c ∈ P.boundary ℝ) (hd : d ∈ P.boundary ℝ)
    (hcd : c ≠ d) {g : P2 → X}
    (hg : ContinuousOn g (P.boundary ℝ)) (hgi : InjOn g (P.boundary ℝ))
    (h0 : f a = g c) (h1 : f b = g d)
    (hinter : f '' U ∩ g '' P.boundary ℝ = {f a,f b})
    (hPS : g '' P.boundary ℝ ⊆ S)
    (lP : range (fun y => (H (y,1) : X)) = g '' P.boundary ℝ) :
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ O : Set End, IsOpen O ∧ Qd (closure O) ∧ Qf O ∧
        ((Subtype.val : End → X) '' frontier O = f '' U ∪ g '' V ∨
         (Subtype.val : End → X) '' frontier O = f '' U ∪ g '' W) ∧ Disjoint (Subtype.val '' O) (g '' P.boundary ℝ) := by
  obtain ⟨V,W,hV,hW',hVW,hint,gamma,delta,kN,hdelta,hgr,hdr,aaKq⟩ :=
    aaFI hU hab P hP hPi hc hd hcd
      (hf.mono hUA) hg (hfi.mono hUA) hgi h0 h1 hinter
  have hVP : V ⊆ P.boundary ℝ := subset_union_left.trans hVW.subset
  have hWP : W ⊆ P.boundary ℝ := subset_union_right.trans hVW.subset
  let Z := f '' U ∪ g '' P.boundary ℝ
  have hZE : Z ⊆ End := union_subset hUE (by
    rw [←lP]
    rintro _ ⟨y,rfl⟩
    exact hBE (H (y,1)).property)
  have hZS : Z ⊆ S ∪ f '' A := union_subset
    ((image_mono hUA).trans subset_union_right) (hPS.trans subset_union_left)
  have qUE (y : CY) : (H (y,1) : X) ∈ Z := Or.inr (lP.subset (mem_range_self y))
  have hgZ : range gamma ⊆ Z := hgr.subset.trans
    (union_subset_union_right _ (image_mono hVP))
  have hdZ : range delta ⊆ Z := hdr.subset.trans
    (union_subset_union_right _ (image_mono hWP))
  let gamma' : C(CY,Z) := ⟨fun y => ⟨gamma y,hgZ (mem_range_self y)⟩,
    gamma.continuous.subtype_mk _⟩
  let aNH : C(CY,Z) := ⟨fun y => ⟨delta y,hdZ (mem_range_self y)⟩,
    delta.continuous.subtype_mk _⟩
  let W' : Set Z := Subtype.val ⁻¹' (f '' U)
  let C0 : Set Z := Subtype.val ⁻¹' (g '' V)
  let C1 : Set Z := Subtype.val ⁻¹' (g '' W)
  have hgr' : range gamma' = W' ∪ C0 := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact hgr.subset (mem_range_self y)
    · intro hz
      obtain ⟨y,hy⟩ := hgr.symm.subset hz
      exact ⟨y,Subtype.ext hy⟩
  have hdr' : range aNH = W' ∪ C1 := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact hdr.subset (mem_range_self y)
    · intro hz
      obtain ⟨y,hy⟩ := hdr.symm.subset hz
      exact ⟨y,Subtype.ext hy⟩
  have hC {T : Set P2} (hTP : T ⊆ P.boundary ℝ) :
      (Subtype.val ⁻¹' (g '' T) : Set Z) ⊆
        range (fun y => (⟨H (y,1),qUE y⟩ : Z)) := by
    intro z hz
    obtain ⟨y,hy⟩ := lP.symm.subset ((image_mono hTP) hz)
    exact ⟨y,Subtype.ext hy⟩
  have cGU : C0.Nonempty := ⟨⟨g c,Or.inr (mem_image_of_mem g hc)⟩,
    mem_image_of_mem g (hV.1 (Or.inl rfl))⟩
  have hne1 : C1.Nonempty := ⟨⟨g c,Or.inr (mem_image_of_mem g hc)⟩,
    mem_image_of_mem g (hW'.1 (Or.inl rfl))⟩
  have hdiff : range gamma ≠ range delta := by
    intro hh
    obtain ⟨p,_,hp0,hp1⟩ := hV.aDH hcd
    let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
    have hmg : g (p m) ∈ range gamma := hgr.symm.subset (Or.inr (mem_image_of_mem g (p m).property))
    have hmU := aaKq.subset ⟨hmg,hh ▸ hmg⟩
    have rP := hinter.subset ⟨hmU,mem_image_of_mem g (hVP (p m).property)⟩
    rcases rP with heq | heq
    · have hmc : (p m : P2) = c := hgi (hVP (p m).property) hc (heq.trans h0)
      have hm0 : m = 0 := p.injective (Subtype.ext (hmc.trans hp0.symm))
      have hm := congrArg (fun t : unitInterval => (t : ℝ)) hm0
      norm_num [m] at hm
    · have hmd : (p m : P2) = d := hgi (hVP (p m).property) hd (heq.trans h1)
      have hm1 : m = 1 := p.injective (Subtype.ext (hmd.trans hp1.symm))
      have hm := congrArg (fun t : unitInterval => (t : ℝ)) hm1
      norm_num [m] at hm
  have hdiff' : range gamma' ≠ range aNH := by
    intro hh
    apply hdiff
    have hv := congrArg ((Subtype.val : Z → X) '' ·) hh
    rw [←Set.range_comp,←Set.range_comp] at hv
    exact hv
  obtain ⟨O,ho,hko,f6Z,hfo,aaKs⟩ := s.aaDq L hk
    hA hf hfi hWA hW kS q aFL F hFi dgv dbD hZE hZS H hBE qUE v hvn hFB
    gamma' aNH (fun _ _ hh => kN (congrArg Subtype.val hh))
    (fun _ _ hh => hdelta (congrArg Subtype.val hh)) hgr' hdr' (hC hVP) (hC hWP)
    cGU hne1 hdiff'
  refine ⟨V,W,hV,hW',hVW,hint,O,ho,hko,f6Z,?_,?_⟩
  · rcases hfo with hh | hh
    · left
      rw [hh,←Set.range_comp]
      exact hgr
    · right
      rw [hh,←Set.range_comp]
      exact hdr
  · apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hzp
    obtain ⟨y,hy⟩ := lP.symm.subset hzp
    exact disjoint_left.mp aaKs hz ⟨y,Subtype.ext hy⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qSu
    (m : (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ) (hw : m w = 1) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ z,(L z).2 = m z := by
  let a := m (1,0)
  let b := m (0,1)
  have hm (z : ℝ × ℝ) : m z = a*z.1+b*z.2 := by
    have hz : z = z.1 • (1,0) + z.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [hz,map_add,map_smul,map_smul]
    change z.1*a+z.2*b = a*z.1+b*z.2
    ring
  let f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => (b*z.1-a*z.2,m z)
      map_add' := by intro x y; ext <;> simp [map_add] <;> ring
      map_smul' := by intro r x; ext <;> simp [map_smul] <;> ring }
  have hpos : 0 < a*a+b*b := by
    have hw' := (hm w).symm.trans hw
    by_contra hh
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    simp [ha,hb] at hw'
  have hfi : Function.Injective f := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change b*x.1-a*x.2=b*y.1-a*y.2 at h1
    change m x=m y at h2
    rw [hm,hm] at h2
    have hx : (a*a+b*b)*(x.1-y.1)=0 := by nlinarith [congrArg (a*·) h2,congrArg (b*·) h1]
    have hy : (a*a+b*b)*(x.2-y.2)=0 := by nlinarith [congrArg (b*·) h2,congrArg (a*·) h1]
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hpos.ne'))
      (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hpos.ne'))
  exact ⟨(LinearEquiv.ofBijective f ⟨hfi,LinearMap.surjective_of_injective hfi⟩).toContinuousLinearEquiv,
    fun _ => rfl⟩
theorem aaET
    {X : Type*} [MetricSpace X] [PreconnectedSpace X]
    {O : Set X} (hO : IsOpen O) (hsc : Qf O)
    (kZ : closure O ≠ univ) (hcompact : Qd (frontier O))
    (hconn : IsConnected (frontier O))
    (abp : ∀ x ∈ frontier O, ∃ H : Qa X (ℝ × ℝ),
      x ∈ H.source ∧ ∃ (m : (ℝ × ℝ) →L[ℝ] ℝ) (w : ℝ × ℝ),
        m w = 1 ∧ Convex ℝ H.target ∧
        ∀ y ∈ H.source,y ∈ frontier O ↔ m (H y) = 0) :
    frontier (closure O) = frontier O ∧ Qf (closure O) := by
  let : SimplyConnectedSpace O := hsc
  have hne : O.Nonempty := (isConnected_iff_connectedSpace.mpr inferInstance).nonempty
  have cW := aaEU hO hne kZ hconn (by
    intro x hx
    obtain ⟨H,hxH,m,w,hm,hcv,hf⟩ := abp x hx
    exact ⟨H,hxH,m,hcv,hf⟩)
  refine ⟨cW,aaEV hO hcompact hconn.nonempty
    cW ?_ hsc⟩
  intro x
  obtain ⟨H,hxH,m,w,hm,hcv,hf⟩ := abp x x.property
  have hreg : closure (interior (closure O)) = closure O := by
    apply Subset.antisymm
    · exact closure_minimal interior_subset isClosed_closure
    · exact closure_mono (interior_mono subset_closure |>.trans' hO.interior_eq.symm.subset)
  have hsign := dXw isClosed_closure hreg
    (cW.symm ▸ x.property) H hxH m hcv (by simpa only [cW] using hf)
  have bj3 : ∃ (k : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ),k v = 1 ∧
      (∀ y ∈ H.source,y ∈ closure O ↔ 0 ≤ k (H y)) ∧
      ∀ y ∈ H.source,y ∈ frontier O ↔ k (H y) = 0 := by
    rcases hsign with hp | hn
    · exact ⟨m,w,hm,hp,hf⟩
    · refine ⟨-m,-w,by simpa using hm,?_,?_⟩
      · intro y hy; simpa using hn y hy
      · intro y hy; simpa using hf y hy
  obtain ⟨k,v,hkv,kH,hzero⟩ := bj3
  obtain ⟨L,hL⟩ := qSu k v hkv
  let T := H.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hTs : T.source = H.source := by ext y; simp [T]
  have hval (y : X) : (T y).2 = k (H y) := hL _
  refine ⟨T,hTs.symm ▸ hxH,?_,?_⟩
  · intro y hy
    rw [hval]
    exact kH y (hTs.subset hy)
  · intro y hy
    have hyH := hTs.subset hy
    have bnl : O = closure O \ frontier O := by rw [closure_sdiff_frontier,hO.interior_eq]
    rw [hval,mem_compl_iff,bnl,mem_sdiff,kH y hyH,hzero y hyH]
    constructor
    · intro hh
      by_contra hn
      exact hh ⟨(lt_of_not_ge hn).le,(lt_of_not_ge hn).ne'⟩
    · rintro hh ⟨hge,hne⟩
      exact hne (le_antisymm hh hge)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X α : Type*} [Qb X] [T2Space X]
  {e : α → Qa X V3} {R : Set X}
omit [T2Space X] in
theorem j3.qRw
    {ι : Type*} (he : j3 e R) (s : Finset ι) (Q : ι → Set X)
    (hQ : ∀ i ∈ s, j3 e (Q i))
    (lU : ∀ i ∈ s, Q i ⊆ interior R)
    (hdis : (s : Set ι).Pairwise fun i j => Disjoint (Q i) (Q j)) :
    j3 e (R \ ⋃ i ∈ s, interior (Q i)) ∧
      frontier (R \ ⋃ i ∈ s, interior (Q i)) =
        frontier R ∪ ⋃ i ∈ s, frontier (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | @insert i s hi ih =>
    have hQs j hj := hQ j (Finset.mem_insert_of_mem hj)
    have gvH j hj := lU j (Finset.mem_insert_of_mem hj)
    have aaCe : (s : Set ι).Pairwise fun j k => Disjoint (Q j) (Q k) :=
      hdis.mono (Finset.subset_insert i s)
    obtain ⟨hK,hKf⟩ := ih hQs gvH aaCe
    have hi' : i ∈ insert i s := Finset.mem_insert_self i s
    have cW : Disjoint (frontier (R \ ⋃ j ∈ s, interior (Q j))) (frontier (Q i)) := by
      rw [hKf]
      apply disjoint_left.mpr
      intro x hx hxQ
      rcases hx with hxR | hx
      · exact hxR.2 (lU i hi' ((hQ i hi').closed.frontier_subset hxQ))
      · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
        exact disjoint_left.mp
          (hdis (Finset.mem_insert_of_mem hj) hi' (fun hji => hi (hji ▸ hj)))
          ((hQs j hj).closed.frontier_subset hxj) ((hQ i hi').closed.frontier_subset hxQ)
    have hdom := hK.mDq (hQ i hi').dHL
      (by rwa [(hQ i hi').cLC])
    have ccC : Q i ⊆ interior (R \ ⋃ j ∈ s, interior (Q j)) := by
      rw [sdiff_eq_compl_inter,interior_inter,interior_compl,s.closure_biUnion]
      intro x hx
      refine ⟨?_,lU i hi' hx⟩
      intro hh
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hh
      rw [(hQs j hj).aJn] at hxj
      exact disjoint_left.mp
        (hdis hi' (Finset.mem_insert_of_mem hj) (fun hij => hi (hij ▸ hj))) hx hxj
    have hf := qRx hK.closed isOpen_interior
      ((hQ i hi').aJn ▸ ccC)
    have hfi : frontier (interior (Q i)) = frontier (Q i) := by
      simpa only [frontier_compl] using (hQ i hi').cLC
    have heq : R \ ⋃ j ∈ insert i s, interior (Q j) =
        (R \ ⋃ j ∈ s, interior (Q j)) \ interior (Q i) := by
      simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left]
      ext x
      simp only [mem_sdiff,mem_union,not_or]
      tauto
    rw [heq]
    refine ⟨hdom,?_⟩
    rw [hf,hKf,hfi]
    simp only [Finset.mem_insert,iUnion_iUnion_eq_or_left]
    ac_rfl
theorem qNP
    {ι : Type*} (he : j3 e R) (hR : Qd R) (hRc : IsConnected R)
    (s : Finset ι) (Q S : ι → Set X)
    (hQ : ∀ i ∈ s, Qd (Q i))
    (hS : ∀ i ∈ s, oG e (S i))
    (cW : ∀ i ∈ s, frontier (Q i) = S i)
    (hball : ∀ i ∈ s, aPk V3 (Q i) (S i))
    (lU : ∀ i ∈ s, Q i ⊆ interior R)
    (hdis : (s : Set ι).Pairwise fun i j => Disjoint (Q i) (Q j)) :
    Qd (R \ ⋃ i ∈ s, interior (Q i)) ∧
      IsConnected (R \ ⋃ i ∈ s, interior (Q i)) ∧
      j3 e (R \ ⋃ i ∈ s, interior (Q i)) ∧
      frontier (R \ ⋃ i ∈ s, interior (Q i)) = frontier R ∪ ⋃ i ∈ s, S i ∧
      frontier R ⊆ R \ ⋃ i ∈ s, interior (Q i) := by
  have dgu i hi := (hS i hi).iMU (hQ i hi)
    (cW i hi) (hball i hi) he.compatible he.cover
  obtain ⟨hdom,hf⟩ := he.qRw s Q dgu lU hdis
  have hfi (i : ι) (hi : i ∈ s) : frontier (interior (Q i)) = S i := by
    simpa only [frontier_compl,cW i hi] using (dgu i hi).cLC
  obtain ⟨hc,hconn,_,hold⟩ := aaCf s (fun i => interior (Q i))
    hR hRc (fun _ _ => isOpen_interior)
    (fun i hi => by rw [(dgu i hi).aJn]; exact lU i hi)
    (fun i hi => by rw [hfi i hi]; exact (hS i hi).dHK.2)
    (fun i hi j hj hij => by
      change Disjoint (closure (interior (Q i))) (closure (interior (Q j)))
      rw [(dgu i hi).aJn,(dgu j hj).aJn]
      exact hdis hi hj hij)
  refine ⟨hc,hconn,hdom,?_,hold⟩
  rw [hf]
  congr 1
  apply iUnion_congr
  intro i
  apply iUnion_congr
  intro hi
  exact cW i hi
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.qPv
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S) (Q : OpenPartialHomeomorph X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (d : Bool → Set V3) {r : Set V3}
    (hd : ∀ b, c8 P2 (d b) r)
    (oL : d true ∪ d false = Sphere) (hinter : d true ∩ d false = r)
    (p : Bool → V3) (hp : ∀ b, p b ∈ d b \ r)
    {U : Set X} (abY : ∀ b, s.map (p b) ∉ U)
    {β : ℝ} (hβ : 0 < β) (sigma : C3 → V3)
    (aUT : fF sigma (oN ×ˢ Icc 0 β))
    (bpw : MapsTo sigma (oN ×ˢ Icc 0 β) (Q.target ∩ Q.symm ⁻¹' U))
    (dte : ∀ z ∈ oN ×ˢ Icc 0 β,
      z.1.2 = 0 → Q.symm (sigma z) ∈ S)
    (abD : ∀ x ∈ oN ×ˢ Icc 0 β,
      ∀ y ∈ oN ×ˢ Icc 0 β,
      sigma x = sigma y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = 0 ∧ y.2 = β) ∨ (x.2 = β ∧ y.2 = 0)))
    (aNN : s.map '' r = (fun t => Q.symm (sigma ((0, 0), t))) '' Icc 0 β)
    {region : Set X} (hclosed : IsClosed region) (hRU : region ⊆ U)
    (afW : frontier region ∩ S =
      (fun z : P2 => Q.symm (sigma ((z.1, 0), z.2))) ''
        (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) :
    ∃ (φ : P2 → V3) (k : Bool → Set V3),
      fF φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) ∧
      MapsTo φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) Sphere ∧
      (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
        s.map (φ z) = Q.symm (sigma ((z.1, 0), z.2))) ∧
      ((fun t : ℝ => φ (0, t)) '' Icc 0 β = r) ∧
      (∀ b,
        let q := (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β
        c8 P2 (k b) q ∧ k b ⊆ Sphere ∧
        c8 P2 (Sphere \ (k b \ q)) q ∧
        s.map '' q = (fun t => Q.symm (sigma ((if b then 1 / 4 else -1 / 4, 0), t))) '' Icc 0 β ∧
        k b ∩ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = q ∧
        Disjoint (k b) r ∧ region ∩ (s.map '' k b) = s.map '' q) ∧
      Disjoint (k true) (k false) ∧
      (k true ∪ k false) ∪ (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = Sphere ∧
      region ∩ S = (fun z : P2 => Q.symm (sigma ((z.1, 0), z.2))) ''
        (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β) ∧ Disjoint (interior region) S := by
  have mF6 := aUT.isCompact.image_of_continuousOn aUT.continuousOn
  obtain ⟨J, hJ, hSJ, hJQ⟩ :=
    SimplicialComplex.a3s mF6 Q.open_target
      (by rintro _ ⟨x, hx, rfl⟩; exact (bpw hx).1)
  obtain ⟨φ, k, hφ, hφS, egi, hk, hkdis, fs3⟩ :=
    s.aata Q hQ J hJ hJQ hβ sigma aUT
      (fun x hx => interior_subset (hSJ ⟨x, hx, rfl⟩)) dte abD
  let q : Bool → Set V3 := fun b =>
    (fun t : ℝ => φ (if b then 1 / 4 else -1 / 4, t)) '' Icc 0 β
  let rE := φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)
  have aiw {z : P2} (hz : z ∈ Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β) :
      z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β :=
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have gRs : s.map '' rE =
      (fun z : P2 => Q.symm (sigma ((z.1, 0), z.2))) ''
        (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β) := by
    rw [show s.map '' rE = (s.map ∘ φ) '' _ by exact (image_comp _ _ _).symm]
    exact image_congr (fun x hx => egi x (aiw hx))
  have eBO : s.map '' rE ⊆ U := by
    rw [gRs]
    rintro _ ⟨z, hz, rfl⟩
    have hdom : ((z.1, 0), z.2) ∈ oN ×ˢ Icc 0 β := by
      simpa only [aVY, Fin.reduceEq, if_false] using
        aXB (1 : Fin 2) (aiw hz)
    exact (bpw hdom).2
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x, hx⟩, s.map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have f08 : (fun t : ℝ => φ (0, t)) '' Icc 0 β ⊆ Sphere := by
    rintro _ ⟨t, ht, rfl⟩
    exact hφS ⟨by norm_num, ht⟩
  have hrS : r ⊆ Sphere := (hd true).1.trans (subset_union_left.trans oL.subset)
  have qPw : (fun t : ℝ => φ (0, t)) '' Icc 0 β = r := by
    apply (hsi.image_eq_image_iff f08 hrS).mp
    rw [aNN, image_image]
    exact image_congr (fun t ht => egi (0, t) ⟨by norm_num, ht⟩)
  have hkr (b : Bool) : Disjoint (k b) r := by
    rw [← qPw]
    exact (hk b).2.2.2.2.2.2.2
  obtain ⟨bcq, e0T, ana⟩ :=
    s.aath d hd oL hinter p hp abY
      k q (fun b => (hk b).1) (fun b => (hk b).2.1) hkr fs3
      (fun b => (hk b).2.2.2.2.2.2.1) eBO hclosed hRU (afW.trans gRs.symm)
  refine ⟨φ, k, hφ, hφS, egi, qPw, ?_, hkdis, fs3,
    bcq.trans gRs, e0T⟩
  intro b
  exact ⟨(hk b).1, (hk b).2.1, (hk b).2.2.1, (hk b).2.2.2.2.2.1,
    (hk b).2.2.2.2.2.2.1, hkr b, ana b⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
open PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aauj
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S) {β : ℝ}
    (φ : P2 → V3) (k : Bool → Set V3)
    (hφS : MapsTo φ (Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) Sphere)
    (hkS : ∀ b, k b ⊆ Sphere)
    (gRg : ∀ b, Disjoint (k b) ((fun t : ℝ => φ (0, t)) '' Icc 0 β))
    (oL : (k true ∪ k false) ∪
      (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = Sphere)
    (τ : C3 → X)
    (hvalue : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β,
      s.map (φ z) = τ ((z.1, 0), z.2))
    (T L : Set X)
    (n8 : ∀ z ∈ oN ×ˢ Icc 0 β, τ z ∈ T ↔ z.1.1 = 0)
    (mJ : (fun t : ℝ => τ ((0, 0), t)) '' Icc 0 β = L)
    (caps : Bool → Set X) (adJ : ∀ b, Disjoint (caps b) T) :
    let B := (fun z : P2 => τ ((z.1, 0), z.2)) ''
      (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)
    let new := fun b => s.map '' k b ∪ caps b
    B ∩ T = L ∧
      Disjoint (s.map '' k true ∪ s.map '' k false) L ∧
      (new true ∪ new false) ∩ T = (S ∩ T) \ L ∧
      ∀ O : Set X, B ⊆ O → (∀ b, caps b ⊆ O) →
        (new true ∪ new false) \ O = S \ O ∧
        ∀ A : Set X, Disjoint A O → (new true ∪ new false) ∩ A = S ∩ A := by
  classical
  dsimp only
  let B := (fun z : P2 => τ ((z.1, 0), z.2)) ''
    (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)
  let R := s.map '' k true ∪ s.map '' k false
  have aiw {z : P2} (hz : z ∈ Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β) :
      z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β :=
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have aa9 {z : P2} (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β) :
      ((z.1, 0), z.2) ∈ oN ×ˢ Icc 0 β := by
    simpa only [aVY, Fin.reduceEq, if_false] using
      aXB (1 : Fin 2) hz
  have kdd : s.map '' Sphere = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := s.parametrization.surjective ⟨x, hx⟩
      exact ⟨z, z.property, (s.map_eq z).trans (congrArg Subtype.val hz)⟩
  have aauk : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x, hx⟩, s.map_eq ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have sW : s.map '' (φ '' (Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc 0 β)) = B := by
    rw [image_image]
    exact image_congr (fun z hz => hvalue z (aiw hz))
  have hS : R ∪ B = S := by
    rw [← kdd, ← oL, image_union, image_union, sW]
  have hBT : B ∩ T = L := by
    rw [← mJ]
    apply Subset.antisymm
    · rintro x ⟨⟨z, hz, hzx⟩, hxT⟩
      have hzero : z.1 = 0 := (n8 _ (aa9 (aiw hz))).mp
        (by simpa only [hzx] using hxT)
      refine ⟨z.2, hz.2, ?_⟩
      simpa only [hzero] using hzx
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨(0, t), ⟨by norm_num, ht⟩, rfl⟩,
        (n8 _ (aa9 (show (0, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc 0 β from
          ⟨by norm_num, ht⟩))).mpr rfl⟩
  have fm3 (b : Bool) : Disjoint (s.map '' k b) L := by
    rw [← mJ]
    apply Set.disjoint_left.mpr
    rintro x ⟨y, hy, hyx⟩ ⟨t, ht, htx⟩
    have heq : s.map y = s.map (φ (0, t)) :=
      hyx.trans (htx.symm.trans (hvalue (0, t) ⟨by norm_num, ht⟩).symm)
    have mFT : y = φ (0, t) := aauk (hkS b hy) (hφS ⟨by norm_num, ht⟩) heq
    exact Set.disjoint_left.mp (gRg b) hy ⟨t, ht, mFT.symm⟩
  have hRL : Disjoint R L := by
    exact disjoint_union_left.mpr ⟨fm3 true, fm3 false⟩
  have mFU : ((s.map '' k true ∪ caps true) ∪ (s.map '' k false ∪ caps false)) ∩ T =
      R ∩ T := by
    ext x
    have ht := fun hx : x ∈ caps true => Set.disjoint_left.mp (adJ true) hx
    have hf := fun hx : x ∈ caps false => Set.disjoint_left.mp (adJ false) hx
    simp only [R, mem_inter_iff, mem_union]
    tauto
  refine ⟨hBT, hRL, ?_, ?_⟩
  · rw [mFU]
    ext x
    have hSx : x ∈ S ↔ x ∈ R ∨ x ∈ B := by rw [← hS]; rfl
    have hLx : x ∈ L ↔ x ∈ B ∧ x ∈ T := by rw [← hBT]; rfl
    have hnot := fun hx : x ∈ R => Set.disjoint_left.mp hRL hx
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  · intro O hBO ebt
    have ayC : ((s.map '' k true ∪ caps true) ∪ (s.map '' k false ∪ caps false)) \ O =
        S \ O := by
      ext x
      have hSx : x ∈ S ↔ x ∈ R ∨ x ∈ B := by rw [← hS]; rfl
      have hB := @hBO x
      have ht : x ∈ caps true → x ∈ O := fun hx => ebt true hx
      have hf : x ∈ caps false → x ∈ O := fun hx => ebt false hx
      simp only [R, mem_sdiff, mem_union] at hSx ⊢
      tauto
    refine ⟨ayC, ?_⟩
    intro A hAO
    ext x
    have hn := fun hx : x ∈ A => Set.disjoint_left.mp hAO hx
    have hx := Set.ext_iff.mp ayC x
    simp only [mem_sdiff] at hx
    simp only [mem_inter_iff]
    tauto
end PoincareMT.aY
end
section
open Set Geometry Module Filter
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaus
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (K : SimplicialComplex ℝ E) (g : E → X)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (k9 : ∀ i, ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V3) (hG : G.faces.Finite)
    (hGQ : G.space ⊆ Q.target)
    (hGt : G.space ⊆ convexHull ℝ (A '' (s : Set E)))
    (dQ : X ≃ₜ X) {W : Set X} (hW : IsOpen W)
    (cLK : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W)
    (hagree : dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W)
    (aar : Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E))) :
    ∀ w : G.vertices,
      (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1 := by
  classical
  have himage : A '' convexHull ℝ (s : Set E) = convexHull ℝ (A '' (s : Set E)) :=
    A.toAffineMap.image_convexHull _
  intro w hw
  have hwG : (w : V3) ∈ G.space := G.vertices_subset_space w.property
  have hwQ : (w : V3) ∈ Q.target := hGQ hwG
  have chA : (w : V3) ∈ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) := by
    rw [← closure_sdiff_intrinsicInterior]
    exact ⟨subset_closure (hGt hwG), hw⟩
  obtain ⟨a, ha, has, ha2, _, _, dHW⟩ :=
    kcK K g hgi hs hs3 Q A hmap hA chA
  have hyW : Q.symm w ∈ W := cLK a ha has ha2 dHW
  have f59 : Q.symm w ∈ dQ '' (⋃ i, S i) := (aar.subset ⟨w, hwG, rfl⟩).1
  have hyS : Q.symm w ∈ ⋃ i, S i := (hagree.subset ⟨f59, hyW⟩).1
  have hlocal : ∀ᶠ x in 𝓝 (w : V3), x ∈ G.space ↔
      x ∈ Q '' ((⋃ i, S i) ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) := by
    have hU : IsOpen (Q.target ∩ Q.symm ⁻¹' W) := Q.symm.isOpen_inter_preimage hW
    filter_upwards [hU.mem_nhds ⟨hwQ, hyW⟩] with x hxU
    constructor
    · intro hxG
      have f6t : Q.symm x ∈ dQ '' (⋃ i, S i) := (aar.subset ⟨x, hxG, rfl⟩).1
      have hxS : Q.symm x ∈ ⋃ i, S i := (hagree.subset ⟨f6t, hxU.2⟩).1
      exact ⟨⟨Q.symm x, ⟨hxS, Q.map_target hxU.1⟩, Q.right_inv hxU.1⟩, hGt hxG⟩
    · rintro ⟨⟨y, ⟨hyS, hyQ⟩, hyx⟩, hxt⟩
      have hxS : Q.symm x ∈ ⋃ i, S i := by rw [← hyx, Q.left_inv hyQ]; exact hyS
      have f6t : Q.symm x ∈ dQ '' (⋃ i, S i) := (hagree.symm.subset ⟨hxS, hxU.2⟩).1
      obtain ⟨v, hv, hvx⟩ := himage.symm.subset hxt
      have mF1 : Q (g v) = x := (hA hv).trans hvx
      have hgv : g v = Q.symm x := (Q.left_inv (hmap hv)).symm.trans (congrArg Q.symm mF1)
      obtain ⟨z, hzG, hzx⟩ := aar.symm.subset ⟨f6t, v, hv, hgv⟩
      exact Q.symm.injOn (hGQ hzG) hxU.1 hzx ▸ hzG
  have hmarked : Q (Q.symm w) ∈ G.vertices := by rw [Q.right_inv hwQ]; exact w.property
  obtain ⟨i, hyi⟩ := mem_iUnion.mp hyS
  obtain ⟨O, hO, hwO, _, hOi⟩ := mFc
    S sS hdis Q i hyi (Q.map_target hwQ)
  have hwO' : (w : V3) ∈ O := by simpa only [Q.right_inv hwQ] using hwO
  have bb2 : ∀ᶠ x in 𝓝 (w : V3), x ∈ G.space ↔
      x ∈ Q '' (S i ∩ Q.source) ∩ convexHull ℝ (A '' (s : Set E)) := by
    filter_upwards [hlocal, hO.mem_nhds hwO'] with x hx xQ
    exact hx.trans (and_congr_left (fun _ => hOi x xQ))
  have hdegree := (k9 i a ha has ha2).aauu
      (sS i) hs hs3 has ha2 hgi (hSV.mono_left (subset_iUnion S i))
      ⟨hyi, dHW⟩ Q hQ A hmap hA G hG hmarked
      (by simpa only [Q.right_inv hwQ] using bb2)
  simpa only [Q.right_inv hwQ] using hdegree
theorem aauv
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : ContinuousOn g K.space)
    (hgi : InjOn g K.space) (hSV : Disjoint (⋃ i, S i) (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a.card = 2 →
      ((⋃ i, S i) ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ i, ∀ a ∈ K.faces, a.card = 2 →
      apP e (S i) K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint (⋃ i, S i) D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J P P₀ : SimplicialComplex ℝ V3)
      (H : aCl J.space P₀.space ε)
      (M G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W : Set X),
      J.faces.Finite ∧ Convex ℝ J.space ∧
      convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space ∧ J.space ⊆ Q.target ∧
      P.faces.Finite ∧ P.space = Q '' ((⋃ i, S i) ∩ Q.source) ∩ J.space ∧
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧
      M.faces.Finite ∧ M.space = H.map 1 '' P.space ∧ M.space ⊆ J.space ∧
      (∀ a ∈ M.faces, a.card ≤ 3) ∧
      (∀ a ∈ M.faces,
        convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
          affineSpan ℝ ((a : Set V3) ∪ A '' (s : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
              (convexHull ℝ (A '' (s : Set E)))) ∧
      G.faces.Finite ∧ G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      Q.symm '' G.space = dQ '' (⋃ i, S i) ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ Q.target, dQ (Q.symm x) = Q.symm (H.map 1 x)) ∧
      EqOn dQ id (Q.symm '' J.space)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ dQ '' (⋃ i, S i) ↔ x ∈ M.space) ∧
      IsOpen W ∧ D ⊆ W ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      EqOn dQ id W ∧ dQ '' (⋃ i, S i) ∩ W = (⋃ i, S i) ∩ W ∧
      (∀ i, ∀ a ∈ K.faces, a.card = 2 →
        apP e (dQ '' S i) K g a) ∧
      (Pairwise fun i j => Disjoint (dQ '' S i) (dQ '' S j)) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      (∀ w ∈ M.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : Qa V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0) ∧
      (∀ w : G.vertices,
        (w : V3) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet w).ncard = 1) ∧
      (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).Nonempty) ∧
      (∀ C : G.lJ.pZ.ConnectedComponent,
        ∃! i, Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ dQ '' S i) ∧
    G.space = ⋃ C : G.lJ.pZ.ConnectedComponent,
      C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
    Pairwise (fun C D : G.lJ.pZ.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.akK (fun v => (v.val : V3)))
        (D.toSimpleGraph.akK (fun v => (v.val : V3)))) ∧
    ∀ C : G.lJ.pZ.ConnectedComponent,
      (∃ (n : ℕ) (e : Fin (n + 2) ≃ C),
        C.toSimpleGraph.akK (fun v => (v.val : V3)) =
          Polygon.auJ (fun i => ((e i).val : V3)) ∧
        c8 ℝ (C.toSimpleGraph.akK (fun v => (v.val : V3)))
          (C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))) ∧
        C.toSimpleGraph.akK (fun v => (v.val : V3)) ∩
            intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) =
          {((e 0).val : V3), ((e (Fin.last (n + 1))).val : V3)} ∧
        ∀ v w : C, C.toSimpleGraph.Adj v w ↔ ∃ i : Fin (n + 1),
          (e i.castSucc = v ∧ e i.succ = w) ∨
          (e i.castSucc = w ∧ e i.succ = v)) ∨
      (∃ (n : ℕ) (P : Polygon V3 (n + 3)), Function.Injective P ∧ P.vH ∧
        P.boundary ℝ = C.toSimpleGraph.akK (fun v => (v.val : V3)) ∧
        P.boundary ℝ ⊆ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))) := by
  classical
  obtain ⟨J, P, P₀, H, M, G, dQ, W, hJ, hcv, dtf, hJQ,
      hP, hPs, hP₀, aGq, hM, hMs, hMJ, hMc, hpos, hG, hGs, hGc,
      aar, fsV, dHN, b28, bYB, ciI, hW, hDW,
      c4E, cD1, hagree, bQO, iLN, hdegree, bbo⟩ :=
    aatF
      S sS hdisjoint he K hK g hgc hgi hSV hs hs3 alO k9
      Q hQ A hmap hA hD hSD hε
  have heW (a : Finset E) (ha : a ∈ K.faces) (ha2 : a.card ≤ 2) :
      g '' convexHull ℝ (a : Set E) ⊆ W :=
    c4E a ha (by omega) (by intro h; subst a; omega)
  have hGt : G.space ⊆ convexHull ℝ (A '' (s : Set E)) :=
    fun x hx => (hGs.subset hx).2
  have hGQ : G.space ⊆ Q.target :=
    fun x hx => hJQ (hMJ (hGs.subset hx).1)
  have kdf : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      g '' convexHull ℝ (a : Set E) ⊆ W :=
    fun a ha _ ha2 => heW a ha ha2.le
  have fq := aaus
    S sS hdisjoint K g hgi hSV hs hs3
      (fun i a ha _ ha2 => k9 i a ha ha2) Q hQ A hmap hA
      G hG hGQ hGt dQ hW kdf hagree aar
  have hfinite := qN9 K g hgi hs hs3 (⋃ i, S i)
    (fun a ha _ ha2 => alO a ha ha2) Q A hmap hA G dQ kdf hagree aar
  have hne (v : G.vertices) : (G.lJ.pZ.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    by_cases hv : (v : V3) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E)))
    · rw [hdegree v v.property hv]
      norm_num
    · rw [fq v hv]
      norm_num
  have cHN (C : G.lJ.pZ.ConnectedComponent) :
      ∃! i, Q.symm '' C.toSimpleGraph.akK (fun v => (v.val : V3)) ⊆ dQ '' S i :=
    qPd S sS hdisjoint dQ Q G hGQ
      (aar.subset.trans inter_subset_left) hne C
  have aqt := aauw K g hgi hs hs3
    Q A hmap hA G hG hGc hGt hfinite (fun v hv => hdegree v v.property hv) fq
  exact ⟨J, P, P₀, H, M, G, dQ, W, hJ, hcv, dtf, hJQ,
    hP, hPs, hP₀, aGq, hM, hMs, hMJ, hMc, hpos, hG, hGs, hGc,
    aar, fsV, dHN, b28, bYB, ciI, hW, hDW,
    c4E, cD1, hagree, bQO, iLN, hdegree, bbo,
    fq, hfinite, hne, cHN, aqt⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
theorem oG.aauA
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hcover : ∀ x ∈ Q.source, ∃ i, x ∈ (e i).source)
    {d b r c q : Set V3}
    (hd : c8 P2 d r) (hb : c8 P2 b r)
    (hc : c8 P2 c q)
    (hunion : d ∪ b = Sphere) (hinter : d ∩ b = r)
    (hcQ : c ⊆ Q.target) (hcap : (Q.symm '' c) ∩ S = Q.symm '' q)
    (aNN : s.map '' r = Q.symm '' q) :
    ∃ t : oG e ((s.map '' d) ∪ (Q.symm '' c)),
      EqOn t.map s.map d ∧ t.map '' b = Q.symm '' c := by
  have hdS : d ⊆ Sphere := subset_union_left.trans hunion.subset
  have hrS : r ⊆ Sphere := hd.1.trans hdS
  have hrQ : MapsTo s.map r Q.source := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := aNN.subset ⟨x,hx,rfl⟩
    exact hxy ▸ Q.map_target (hcQ (hc.1 hy))
  obtain ⟨n,P,hPi,hP,hPr⟩ := hd.bIv
  let K := P.aSn hP
  have hK := P.bew hP
  have hKr : K.space = r := (P.a69 hP).trans hPr
  have mEa := s.afd.restrict_finite K hK (hKr.subset.trans hrS)
  have hf : fF (Q ∘ s.map) r := by
    rw [←hKr]
    exact mEa.c4F K hK Q hQ
      (fun _ hx => hrQ (hKr.subset hx))
  have hsi : InjOn s.map Sphere := by
    intro x hx y hy hxy
    rw [s.map_eq ⟨x,hx⟩,s.map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val (s.parametrization.injective (Subtype.ext hxy))
  have hfi : InjOn (Q ∘ s.map) r := by
    intro x hx y hy hxy
    exact hsi (hrS hx) (hrS hy) (Q.injOn (hrQ hx) (hrQ hy) hxy)
  have himage : (Q ∘ s.map) '' r = q := by
    rw [image_comp,aNN,image_image]
    exact (image_congr (fun x hx => Q.right_inv (hcQ (hc.1 hx)))).trans (image_id q)
  obtain ⟨er,her,f6u⟩ := hf.akI hfi
  let er' : r ≃ₜ q := er.trans (Homeomorph.setCongr himage)
  have gGK : er'.f8 := her.setCongr rfl himage
  have eBQ (x : r) : s.map x = Q.symm (er' x) := by
    have hx : (er' x : V3) = Q (s.map x) := f6u x
    rw [hx,Q.left_inv (hrQ x.property)]
  exact mFS s he Q hQ hcover hd hb hc hunion hinter hcQ hcap
    er' gGK eBQ
theorem aauB
    {X ι κ : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) (i : κ)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hcover : ∀ x ∈ Q.source, ∃ i, x ∈ (e i).source)
    (d r c q : Bool → Set V3)
    (hd : ∀ b, c8 P2 (d b) (r b))
    (hdS : ∀ b, d b ⊆ Sphere)
    (hb : ∀ b, c8 P2 (Sphere \ (d b \ r b)) (r b))
    (aauC : Disjoint (d true) (d false))
    (hc : ∀ b, c8 P2 (c b) (q b))
    (hcQ : ∀ b, c b ⊆ Q.target)
    (f4x : Disjoint (c true) (c false))
    (hcap : ∀ b, (Q.symm '' c b) ∩ (⋃ j, S j) = Q.symm '' q b)
    (aNN : ∀ b, (sS i).map '' r b = Q.symm '' q b) :
    ∃ t : ∀ b : Bool, oG e (((sS i).map '' d b) ∪ (Q.symm '' c b)),
      (∀ b, EqOn (t b).map (sS i).map (d b) ∧
        (t b).map '' (Sphere \ (d b \ r b)) = Q.symm '' c b) ∧
      Disjoint (((sS i).map '' d true) ∪ (Q.symm '' c true))
        (((sS i).map '' d false) ∪ (Q.symm '' c false)) ∧
      ∀ b j, j ≠ i →
        Disjoint (((sS i).map '' d b) ∪ (Q.symm '' c b)) (S j) := by
  classical
  have cLN : MapsTo (sS i).map Sphere (S i) := by
    intro x hx
    rw [(sS i).map_eq ⟨x,hx⟩]
    exact ((sS i).parametrization ⟨x,hx⟩).property
  have hsi : InjOn (sS i).map Sphere := by
    intro x hx y hy hxy
    rw [(sS i).map_eq ⟨x,hx⟩,(sS i).map_eq ⟨y,hy⟩] at hxy
    exact congrArg Subtype.val ((sS i).parametrization.injective (Subtype.ext hxy))
  have hrS (b : Bool) : Q.symm '' q b ⊆ S i := by
    rw [←aNN b]
    rintro _ ⟨x,hx,rfl⟩
    exact cLN (hdS b ((hd b).1 hx))
  have eVe (b : Bool) : (Q.symm '' c b) ∩ S i = Q.symm '' q b := by
    apply Subset.antisymm
    · intro x hx
      exact (hcap b).subset ⟨hx.1,(subset_iUnion S i) hx.2⟩
    · intro x hx
      exact ⟨((hcap b).symm.subset hx).1,hrS b hx⟩
  have hunion (b : Bool) : d b ∪ (Sphere \ (d b \ r b)) = Sphere := by
    ext x
    have hd' := @hdS b x
    simp only [mem_union,mem_sdiff]
    tauto
  have hinter (b : Bool) : d b ∩ (Sphere \ (d b \ r b)) = r b := by
    ext x
    have hr' := @(hd b).1 x
    have hd' := @hdS b x
    simp only [mem_inter_iff,mem_sdiff]
    tauto
  choose t ht htb using fun b => (sS i).aauA he Q hQ hcover
    (hd b) (hb b) (hc b) (hunion b) (hinter b) (hcQ b) (eVe b) (aNN b)
  have hret : Disjoint ((sS i).map '' d true) ((sS i).map '' d false) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
    have huv := hsi (hdS true hu) (hdS false hv) (hux.trans hvx.symm)
    exact Set.disjoint_left.mp aauC hu (huv.symm ▸ hv)
  have dXN : Disjoint (Q.symm '' c true) (Q.symm '' c false) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,hux⟩ ⟨v,hv,hvx⟩
    have huv := Q.symm.injOn (hcQ true hu) (hcQ false hv) (hux.trans hvx.symm)
    exact Set.disjoint_left.mp f4x hu (huv.symm ▸ hv)
  have gPH (b : Bool) : Q.symm '' q b ⊆ (sS i).map '' d b := by
    rw [←aNN b]
    exact image_mono (hd b).1
  have bDT (b : Bool) : (sS i).map '' d b ⊆ S i := by
    rintro _ ⟨x,hx,rfl⟩
    exact cLN (hdS b hx)
  refine ⟨t,fun b => ⟨ht b,htb b⟩,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro x (hxt | hxc) (hxf | hxd)
    · exact Set.disjoint_left.mp hret hxt hxf
    · exact Set.disjoint_left.mp hret hxt
        (gPH false ((eVe false).subset ⟨hxd,bDT true hxt⟩))
    · exact Set.disjoint_left.mp hret
        (gPH true ((eVe true).subset ⟨hxc,bDT false hxf⟩)) hxf
    · exact Set.disjoint_left.mp dXN hxc hxd
  · intro b j hji
    apply Set.disjoint_left.mpr
    rintro x (hxd | hxc) hxj
    · exact Set.disjoint_left.mp (hdis hji.symm) (bDT b hxd) hxj
    · have hr := (hcap b).subset ⟨hxc,(subset_iUnion S j) hxj⟩
      exact Set.disjoint_left.mp (hdis hji.symm) (hrS b hr) hxj
end PoincareMT.aY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaQU
    {E X ι κ : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hS : ∀ i, S i ⊆ g '' K.space)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (x : X) (hx : x ∈ (g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i))
    (cW : Disjoint
      (connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x)
      (g '' intrinsicFrontier ℝ (convexHull ℝ (t : Set E)))) :
    ∃ i, connectedComponentIn ((g '' convexHull ℝ (t : Set E)) ∩ (⋃ i, S i)) x = S i ∧
      S i ⊆ interior (g '' convexHull ℝ (t : Set E)) := by
  obtain ⟨γ,hγ,C,P,hC,_,aLv,_,a38,d9e,bb2⟩ :=
    mLX he K hK g hg hgi S sS hS hdis ht
  let : Finite γ := hγ
  obtain ⟨c,hxc⟩ := mem_iUnion.mp (a38.symm.subset hx)
  obtain ⟨i,hci,_⟩ := bb2 c
  obtain ⟨ball⟩ := bUI
    (dgI t (K.indep ht) ht4)
    (ContinuousLinearEquiv.refl ℝ V3) hg (K.convexHull_subset_space ht) hgi
  have b6w : IsConnected (S i) := isConnected_iff_connectedSpace.mpr
    ((sS i).parametrization.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by simp) (0 : V3) zero_le_one)))
  have bJs : Disjoint (P c) (frontier (g '' convexHull ℝ (t : Set E))) := by
    rw [ball.frontier_eq,←d9e c x hxc]
    exact cW
  obtain ⟨hEq,hint⟩ := aaQ4
    ball.isCompact.isClosed (sS i).isCompact.isClosed b6w P
    (fun c => (hC c).2.2.2.2.2.1.isClosed) aLv
    (fun y hy => a38.symm.subset ⟨hy.2,mem_iUnion.mpr ⟨i,hy.1⟩⟩)
    c ⟨x,hxc⟩ hci
    (fun y hy => (a38.subset (mem_iUnion.mpr ⟨c,hy⟩)).1) bJs
  exact ⟨i,(d9e c x hxc).trans hEq,hint⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aaQB
    {X γ : Type*} [Qb X] [Finite γ]
    {B S : Set X} (P : γ → Set X) (hP : ∀ c, IsClosed (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : S ∩ B ⊆ ⋃ c, P c) (c : γ) {x : X}
    (hxc : x ∈ P c) (hx : x ∈ closure (S ∩ interior B)) :
    (P c ∩ interior B).Nonempty := by
  classical
  let O := (⋃ d : {d : γ // d ≠ c}, P d)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite fun d : {d : γ // d ≠ c} => hP d).isOpen_compl
  have xQ : x ∈ O := by
    intro hx
    obtain ⟨d,hd⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hdis d.property) hd hxc
  obtain ⟨y,hyO,hyS,hyB⟩ := _root_.mem_closure_iff.mp hx O hO xQ
  obtain ⟨d,hyd⟩ := mem_iUnion.mp (hcover ⟨hyS,interior_subset hyB⟩)
  have hdc : d = c := by
    by_contra hn
    exact hyO (mem_iUnion.mpr ⟨⟨d,hn⟩,hyd⟩)
  exact ⟨y,hdc ▸ hyd,hyB⟩
theorem aaQD
    {X γ : Type*} [Qb X] [Finite γ]
    {B S r : Set X} (hB : IsClosed B) (hS : IsClosed S)
    (P : γ → Set X) (hP : ∀ c, IsClosed (P c))
    (hdis : Pairwise fun c d => Disjoint (P c) (P d))
    (hcover : S ∩ B ⊆ ⋃ c, P c)
    (c : γ) (hcS : P c ⊆ S) (hcB : P c ⊆ B)
    (cW : P c ∩ frontier B = r) (hne : (P c \ r).Nonempty)
    (D : Bool → Set X) (oL : D false ∪ D true = S)
    (hinter : D false ∩ D true = r)
    (hconn : ∀ b, IsConnected (D b \ r))
    (hclosure : ∀ b, closure (D b \ r) = D b)
    (hout : ¬ S ⊆ B) :
    ∃ b, P c = D b := by
  classical
  let O := (S \ interior B) ∪ ⋃ d : {d : γ // d ≠ c}, P d
  have hO : IsClosed O := (hS.sdiff isOpen_interior).union
    (isClosed_iUnion_of_finite fun d => hP d)
  have hSO : S ⊆ P c ∪ O := by
    intro x hx
    by_cases hxi : x ∈ interior B
    · obtain ⟨d,hxd⟩ := mem_iUnion.mp (hcover ⟨hx,interior_subset hxi⟩)
      by_cases hdc : d = c
      · exact Or.inl (hdc ▸ hxd)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨d,hdc⟩,hxd⟩))
    · exact Or.inr (Or.inl ⟨hx,hxi⟩)
  have kS : P c ∩ O ⊆ r := by
    rintro x ⟨hxc,hxo⟩
    rcases hxo with hxo | hxo
    · exact cW.subset ⟨hxc,hB.closure_eq.symm ▸ hcB hxc,hxo.2⟩
    · obtain ⟨d,hxd⟩ := mem_iUnion.mp hxo
      exact (disjoint_left.mp (hdis d.property) hxd hxc).elim
  have hDS (b : Bool) : D b ⊆ S := by
    cases b
    · exact subset_union_left.trans oL.subset
    · exact subset_union_right.trans oL.subset
  have kH (b : Bool) (nZ : ((D b \ r) ∩ P c).Nonempty) : D b ⊆ P c := by
    have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp
      (hconn b).isPreconnected (P c) O (hP c) hO
      (sdiff_subset.trans ((hDS b).trans hSO))
      (show (D b \ r) ∩ (P c ∩ O) = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun x hx => hx.1.2 (kS hx.2)))
    have hi : D b \ r ⊆ P c := by
      rcases hsplit with h | h
      · exact h
      · obtain ⟨x,hxd,hxc⟩ := nZ
        exact (hxd.2 (kS ⟨hxc,h hxd⟩)).elim
    rw [←hclosure b]
    exact closure_minimal hi (hP c)
  obtain ⟨x,hxc,hxr⟩ := hne
  have hxS := oL.symm.subset (hcS hxc)
  obtain ⟨b,hxb⟩ : ∃ b, x ∈ D b := by
    rcases hxS with hx | hx
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩
  have hb := kH b ⟨x,⟨hxb,hxr⟩,hxc⟩
  refine ⟨b,Subset.antisymm ?_ hb⟩
  intro y hyc
  by_contra hyn
  have hyS := oL.symm.subset (hcS hyc)
  have b7s : y ∈ D (!b) := by
    cases b
    · exact hyS.resolve_left hyn
    · exact hyS.resolve_right hyn
  have hyr : y ∉ r := by
    intro hy
    have hboth := hinter.symm.subset hy
    cases b
    · exact hyn hboth.1
    · exact hyn hboth.2
  have qWC := kH (!b) ⟨y,⟨b7s,hyr⟩,hyc⟩
  apply hout
  rw [←oL]
  cases b
  · exact union_subset (hb.trans hcB) (qWC.trans hcB)
  · exact union_subset (qWC.trans hcB) (hb.trans hcB)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaSB
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {A B T Z : Set E} (hAK : A ⊆ K.space) (hBK : B ⊆ K.space)
    (hTK : T ⊆ K.space) (H : A ≃ₜ B) {h : E → E}
    (hval : ∀ x : A, h x = (H x : E))
    (hT : ∀ x ∈ A, h x ∈ T ↔ x ∈ T) (hZA : Z ⊆ A) (hZT : Z ⊆ T)
    (hcc : ∀ x ∈ g '' Z,
      connectedComponentIn ((g '' A) ∩ (g '' T)) x = g '' Z) :
    ∀ x ∈ g '' (h '' Z),
      connectedComponentIn ((g '' B) ∩ (g '' T)) x = g '' (h '' Z) := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let J := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : K.space ≃ₜ (g '' K.space) :=
    J.trans (Homeomorph.setCongr (image_eq_range g K.space).symm)
  have hpr (x : K.space) : g x = (pr x : X) := rfl
  have himage : h '' (A ∩ T) = B ∩ T := by
    apply Subset.antisymm
    · rintro _ ⟨x,⟨hxA,hxT⟩,rfl⟩
      refine ⟨?_,(hT x hxA).mpr hxT⟩
      rw [hval ⟨x,hxA⟩]
      exact (H ⟨x,hxA⟩).property
    · intro y hy
      let x := H.symm ⟨y,hy.1⟩
      have hx : h x = y := by rw [hval x]; exact congrArg Subtype.val (H.apply_symm_apply _)
      exact ⟨x,⟨x.property,(hT x x.property).mp (hx.symm ▸ hy.2)⟩,hx⟩
  have hinter (W : Set E) (hWK : W ⊆ K.space) :
      g '' (W ∩ T) = (g '' W) ∩ (g '' T) :=
    image_inter_on (fun x hx y hy hxy => hgi (hTK hx) (hWK hy) hxy)
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have mMy : z ∈ A ∩ T := ⟨hZA hz,hZT hz⟩
  have hold := pr.gRY hpr
    (inter_subset_left.trans hAK) mMy
  rw [hinter A hAK,hcc _ (mem_image_of_mem g hz)] at hold
  have hold' : connectedComponentIn (A ∩ T) z = Z :=
    (hgi.image_eq_image_iff
      ((connectedComponentIn_subset _ _).trans (inter_subset_left.trans hAK))
      (hZA.trans hAK)).mp hold
  have aJy := H.gRY hval inter_subset_left mMy
  rw [hold',himage] at aJy
  have fui : h z ∈ B ∩ T := himage.subset (mem_image_of_mem h mMy)
  have hnew := pr.gRY hpr
    (inter_subset_left.trans hBK) fui
  rw [hinter B hBK,←aJy] at hnew
  exact hnew.symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.ab9f
    (P : uY e R j) (hR : Qd R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {t : ℝ} (ht : t ∈ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ)) (z : D) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qa X V3),
      ell.contLinear v = 1 ∧ P.slice t z ∈ B.source ∧ ell (B (P.slice t z)) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (∀ x ∈ B.source, x ∈ P.vY ↔ 0 ≤ ell (B x)) ∧
      ((B.source ⊆ interior R ∧
        ∀ x ∈ B.source, x ∈ P.slice t '' D ↔ ell (B x) = 0) ∨
       ∃ eta : V3 →ᴬ[ℝ] ℝ,
        (∀ x ∈ B.source, (x ∈ frontier R ∧ x ∈ P.vY) ↔
          ell (B x) = 0 ∧ 0 ≤ eta (B x)) ∧
        ∀ x ∈ B.source, x ∈ P.slice t '' D ↔ ell (B x) = 0 ∧ eta (B x) ≤ 0) := by
  obtain ⟨H, ε, hε, hzH, hHz, lV, hpair⟩ :=
    P.achv hR he hopen ht z
  let c : V3 ≃L[ℝ] C3 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h4P : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have ndi : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have aj7 : k7 c.symm.toHomeomorph.toOpenPartialHomeomorph
      c.symm.toHomeomorph.toOpenPartialHomeomorph.source :=
    adV c.symm.toContinuousAffineEquiv.toContinuousAffineMap
      isOpen_univ
  have bzH (J : Qa C3 V3)
      (hJ : k7 J J.source) (i : ι) :
      (e i).symm.trans (H.trans J) ∈ jz V3 := by
    apply (amL _).mpr
    have h : k7 (((e i).symm.trans H).trans J)
        (((e i).symm.trans H).trans J).source := hJ.comp (lV i).1
    simpa only [OpenPartialHomeomorph.trans_assoc] using h
  rcases hpair with ⟨lU, kH, hcap⟩ | ⟨wD, kH, hcap⟩
  · let J := c.symm.toHomeomorph.toOpenPartialHomeomorph
    let B := H.trans J
    let ell : V3 →ᴬ[ℝ] ℝ :=
      (ε • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).comp
        c.toContinuousAffineEquiv.toContinuousAffineMap
    have hBs : B.source = H.source := by
      change H.source ∩ H ⁻¹' (univ : Set C3) = H.source
      rw [preimage_univ, inter_univ]
    have hell (x : X) : ell (B x) = ε * (H x).2 := by
      change ε * (c (c.symm (H x))).2 = ε * (H x).2
      rw [c.apply_symm_apply]
    have hv : ell.contLinear (c.symm ((0 : ℝ × ℝ), ε)) = 1 := by
      change ε * (c (c.symm ((0 : ℝ × ℝ), ε))).2 = 1
      rw [c.apply_symm_apply]
      exact h4P
    refine ⟨ell, c.symm ((0 : ℝ × ℝ), ε), B, hv, hBs.symm.subset hzH, ?_,
      bzH J aj7, ?_, Or.inl ⟨hBs.subset.trans lU, ?_⟩⟩
    · rw [hell, hHz]
      exact mul_zero ε
    · intro x hx
      rw [hell]
      exact kH x (hBs.subset hx)
    · intro x hx
      rw [hell]
      have hmul : ε * (H x).2 = 0 ↔ (H x).2 = 0 := by
        simp only [mul_eq_zero, ndi, false_or]
      exact (hcap x (hBs.subset hx)).trans hmul.symm
  · obtain ⟨F, hF, hF0, afR, hold, hnew⟩ := rwC ε hε
    let J := F.toOpenPartialHomeomorph.trans c.symm.toHomeomorph.toOpenPartialHomeomorph
    let B := H.trans J
    let a : C3 →ᴬ[ℝ] ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).toContinuousAffineMap
    let ell : V3 →ᴬ[ℝ] ℝ := a.comp c.toContinuousAffineEquiv.toContinuousAffineMap
    let eta : V3 →ᴬ[ℝ] ℝ :=
      (ε • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).comp
        c.toContinuousAffineEquiv.toContinuousAffineMap
    have hJs : J.source = univ := by
      simp only [J, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    have hBs : B.source = H.source := by
      change (H.trans J).source = H.source
      rw [OpenPartialHomeomorph.trans_source, hJs, preimage_univ, inter_univ]
    have hJ : k7 J J.source := aj7.comp hF.1
    have hell (x : X) : ell (B x) = (F (H x)).1.1 := by
      change (c (c.symm (F (H x)))).1.1 = (F (H x)).1.1
      rw [c.apply_symm_apply]
    have jh (x : X) : eta (B x) = ε * (F (H x)).2 := by
      change ε * (c (c.symm (F (H x)))).2 = ε * (F (H x)).2
      rw [c.apply_symm_apply]
    have hv : ell.contLinear (c.symm ((1, 0), (0 : ℝ))) = 1 := by
      change (c (c.symm ((1, 0), (0 : ℝ)))).1.1 = 1
      rw [c.apply_symm_apply]
    have ha : a.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : a.toAffineMap.linear ((1, 0), (0 : ℝ)) = 1 := rfl
      rw [h] at hval
      norm_num at hval
    have cW := H.aN7 a ha wD
    have bBl (x : X) (hx : x ∈ H.source) :
        x ∈ frontier R ↔ (H x).1.1 = 0 := (cW.apply_mem_iff hx).symm
    refine ⟨ell, c.symm ((1, 0), (0 : ℝ)), B, hv, hBs.symm.subset hzH, ?_,
      bzH J hJ, ?_, Or.inr ⟨eta, ?_, ?_⟩⟩
    · rw [hell, hHz, hF0]
      rfl
    · intro x hx
      rw [hell]
      exact (kH x (hBs.subset hx)).trans (afR (H x))
    · intro x hx
      have hxH := hBs.subset hx
      rw [hell, jh]
      constructor
      · intro h
        exact (hold (H x)).mp ⟨(bBl x hxH).mp h.1, ((kH x hxH).mp h.2).2⟩
      · intro h
        obtain ⟨ha0, hb0⟩ := (hold (H x)).mpr h
        exact ⟨(bBl x hxH).mpr ha0,
          (kH x hxH).mpr ⟨ha0.symm.le, hb0⟩⟩
    · intro x hx
      rw [hell, jh]
      exact (hcap x (hBs.subset hx)).trans (and_comm.trans (hnew (H x)))
end PoincareMT.aY
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
theorem m9i {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (w : C(X0, V3))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target) :
    let g : C(X0, X0) :=
      ⟨fun x => aOP (w x, q5 phi x),
        aOP.continuous.comp
          (w.continuous.prodMk (q5 phi).continuous)⟩
    aa8 e d (bNH g) := by
  intro g
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  have hempty : aIT e d (bNH g) ∅ :=
    jw.congr_mono isOpen_empty (empty_subset _) (fun _ hx => hx.elim)
  apply ejj (E := V3) e d
    (bNH g) hempty
  intro x _
  obtain ⟨i, j, K, V, f, hK, hV, hxV, _, hVi, hVK, hKt, _, _, _⟩ :=
    jw.coordinates x (mem_univ x)
  let q : V3 → R0 := fun z =>
    ⟨(e i).symm z, br7.symm.subset (mem_univ _)⟩
  have hq : ContinuousOn q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      ((e i).symm.continuousOn.mono hKt)
  have hi : Topology.IsEmbedding (fun z : K.space => (e i).symm z) :=
    (e i).symm.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion hKt)
  have hiq : Topology.IsEmbedding (fun z : K.space => q z) :=
    hi.codRestrict R0 (fun _ => br7.symm.subset (mem_univ _))
  have hxK : e i x ∈ K.space := hVK ⟨x, hxV, rfl⟩
  let z : K.space := ⟨e i x, hxK⟩
  have hqz : q z = x := Subtype.ext ((e i).left_inv (hVi hxV))
  have cpi : V ⊆ range (fun z : K.space => q z) := by
    intro y hy
    exact ⟨⟨e i y, hVK ⟨y, hy, rfl⟩⟩, Subtype.ext ((e i).left_inv (hVi hy))⟩
  have akv : e5 e (fun z => (q z : X0)) K.space :=
    cwN K hK
      ((K.wY (ContinuousAffineMap.id ℝ V3)).afb hK) i hKt
  have hY := jw.cWY K hK akv
  have hwq := akv.aQN K hK hw
  have hg : e5 d (fun z => g (q z)) K.space :=
    hd.achR hY hwq
  exact ⟨K, q, z, hK, hq, hiq, hqz,
    Filter.mem_of_superset (hV.mem_nhds hxV) cpi, akv, hg⟩
end PoincareMT.aY
end
section
open Set Geometry SignType
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem ab0Q
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (T.ad3 s) := by
  classical
  have hbound := T.cE2 hs
  have hpos := Finset.card_pos.mpr ((T.marked 2).nonempty_of_mem_faces hs)
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with hcard | hcard | hcard
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hp : (p : T.index → ℝ × V3) = x := by
      simpa only [hx, Finset.mem_singleton] using hps
    have hq : (q : T.index → ℝ × V3) = x := by
      simpa only [hx, Finset.mem_singleton] using hqs
    have hpq : p = q := Subtype.ext (hp.trans hq.symm)
    subst q
    exact fun _ _ => rfl
  · exact T.ab0y p q hs hcard hps hqs
  · let : Fintype T.ambient.faces := T.finite.fintype
    exact (T.ab0R p q hs hcard hps hqs).mono inter_subset_left
theorem eiR
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    (T.ad3 s ∩ {x | 0 ≤ T.height p x} =
      T.ad3 s ∩ {x | 0 ≤ T.height q x}) ∧
    (T.ad3 s ∩ {x | T.height p x ≤ 0} =
      T.ad3 s ∩ {x | T.height q x ≤ 0}) := by
  have heq := T.ab0Q p q hs hps hqs
  constructor
  · ext x
    apply and_congr_right
    intro hx
    have hsign : sign (T.height p x) = sign (T.height q x) := heq hx
    change 0 ≤ T.height p x ↔ 0 ≤ T.height q x
    rw [← sign_nonneg_iff (a := T.height p x),
      ← sign_nonneg_iff (a := T.height q x), hsign]
  · ext x
    apply and_congr_right
    intro hx
    have hsign : sign (T.height p x) = sign (T.height q x) := heq hx
    change T.height p x ≤ 0 ↔ T.height q x ≤ 0
    rw [← sign_nonpos_iff (a := T.height p x),
      ← sign_nonpos_iff (a := T.height q x), hsign]
end PoincareMT.aY.aoJ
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
theorem ab8G
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (R ∩ wM phi ⁻¹'
        AddCircle.nV p a b) =
      ((R ∩ wM phi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        (R ∩ wM phi ⁻¹' {(a : C0), (b : C0)})) :
    let q := wM phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    ∃ (f : X0 → ℝ) (U : Set X0), IsOpen U ∧ U ⊆ interior R ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, q x = (b : C0) - (f x : C0)) ∧
      (∀ x ∈ U, x ∈ interior N ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier N ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ N, x ∉ frontier R → q x ≠ (a : C0) → x ∈ U := by
  intro q N
  let A := AddCircle.openPartialHomeomorphCoe p c
  let W := interior R ∩ q ⁻¹' A.target
  let f := fun x => b - A.symm (q x)
  have hW : IsOpen W := isOpen_interior.inter (A.open_target.preimage q.continuous)
  have hfc : ContinuousOn f W :=
    continuousOn_const.sub
      (A.symm.continuousOn.comp q.continuous.continuousOn (fun _ hx => hx.2))
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X0) (hx : x ∈ W) : A.symm (q x) ∈ Ioo c (c + p) := by
    simpa only [A, AddCircle.openPartialHomeomorphCoe_source] using A.map_target hx.2
  have bvm (x : X0) (hx : x ∈ W) : ((A.symm (q x) : ℝ) : C0) = q x := A.right_inv hx.2
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + p) := ⟨by linarith, by linarith⟩
  have hsign (x : X0) (hx : x ∈ U) :
      (x ∈ N ↔ 0 ≤ f x) ∧ (x ∈ frontier N ↔ f x = 0) := by
    have hxR : x ∈ R := interior_subset hx.1.1
    have hs := hrep x hx.1
    have hsI : A.symm (q x) ∈ Ico c (c + p) := ⟨hs.1.le, hs.2⟩
    have hsa : a < A.symm (q x) := by
      have h := hx.2.2
      change b - A.symm (q x) < b - a at h
      linarith
    have hmem : x ∈ N ↔ q x ∈ AddCircle.nV p a b := and_iff_right hxR
    have gdy : x ∈ N ↔ 0 ≤ f x := by
      rw [hmem, ← bvm x hx.1, (AddCircle.ejx p) ha.le hb hsI]
      exact ⟨fun h => sub_nonneg.mpr h.2, fun h => ⟨hsa.le, sub_nonneg.mp h⟩⟩
    have ejy : x ∉ frontier R :=
      fun h => disjoint_left.mp disjoint_interior_frontier hx.1.1 h
    refine ⟨gdy, ?_⟩
    change x ∈ frontier (R ∩ q ⁻¹' AddCircle.nV p a b) ↔ f x = 0
    rw [cW]
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff,
      ejy, hxR, and_false, false_or, true_and]
    rw [← bvm x hx.1, AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_left hsa.ne').symm,
      fun h => Or.inr (sub_eq_zero.mp h).symm⟩
  refine ⟨f, U, hU, fun _ hx => hx.1.1, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := kp7 e d hd phi jw c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ b - ContinuousAffineMap.id ℝ ℝ
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1.2⟩)).congr (fun _ _ => rfl)
  · intro x hx
    rw [← bvm x hx.1]
    change ((A.symm (q x) : ℝ) : C0) = (b : C0) - ((b - A.symm (q x) : ℝ) : C0)
    rw [AddCircle.coe_sub]
    abel
  · intro x hx
    constructor
    · intro hi
      have hnonneg := (hsign x hx).1.mp (interior_subset hi)
      apply lt_of_le_of_ne hnonneg
      intro hz
      exact disjoint_left.mp disjoint_interior_frontier hi ((hsign x hx).2.mpr hz.symm)
    · intro hp
      apply (mem_interior_iff_notMem_frontier ((hsign x hx).1.mpr hp.le)).mpr
      exact fun hf => hp.ne' ((hsign x hx).2.mp hf)
  · intro x hx ajL hxb
    have aga : x ∈ interior R := (mem_interior_iff_notMem_frontier hx.1).mpr ajL
    obtain ⟨t, ht, htq⟩ := hx.2
    have htA : t ∈ A.source := by
      change c < t ∧ t < c + p
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      refine ⟨aga, ?_⟩
      change q x ∈ A.target
      rw [← htq]
      exact A.map_source htA
    have hft : f x = b - t := by
      change b - A.symm (q x) = b - t
      rw [← htq]
      exact congrArg (fun t : ℝ => b - t) (A.left_inv htA)
    have hta : a < t := lt_of_le_of_ne ht.1
      (fun h => hxb (htq.symm.trans (congrArg (fun t : ℝ => (t : C0)) h.symm)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.2]
end PoincareMT.aY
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
theorem rri
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (phi eta : C(H0, H0)) {R A : Set X0} (hA : IsClosed A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 eta x = q5 phi x)
    {cut a b theta : ℝ} (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    (lX : theta ∈ ({a, b} : Set ℝ))
    (hreg : bVg e R phi (theta : C0))
    {x : X0} (hx : x ∈ (R ∩ aau eta ⁻¹' {(theta : C0)}) ∩ frontier R) :
    let N := R ∩ aau eta ⁻¹' AddCircle.nV p a b
    let S := R ∩ aau eta ⁻¹' {(theta : C0)}
    ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3) (G : OpenPartialHomeomorph X0 V3),
      psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
      x ∈ G.source ∧ psi (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
      (∀ y ∈ G.source, y ∈ N ∩ frontier R ↔ psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source, y ∈ S ↔ psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  have hxA : x ∉ A := fun h => hx.2.2 (hAR h)
  have bvl (y : X0) (hy : y ∉ A) :
      aau eta y = aau phi y := by
    rw [bBy, bBy, nT y hy]
  have hxq : aau phi x = (theta : C0) :=
    (bvl x hxA).symm.trans hx.1.2
  obtain ⟨d, psi, ell, u, v, T, hd, hpu, hlv, hpv, hxT, hlx, hpx, hT, hR, hB, hq, _⟩ :=
    hreg.2 ⟨x, hx.1.1⟩ hx.2 hxq
  let T' := T.restrOpen Aᶜ hA.isOpen_compl
  have hT' (i : ι) : (e i).symm.trans T' ∈ jz V3 :=
    (e i).blG T (hT i) hA.isOpen_compl
  have hq' (y : R) (hy : (y : X0) ∈ T'.source) :
      aau eta y = ((ell (T' y) + d : ℝ) : C0) := by
    rw [bvl y hy.2]
    exact hq y hy.1
  obtain ⟨lambda, v', G, c4G, gcO, hxG, _, hpG, hG, _, hGN, hGO, hGS⟩ :=
    acr.m7V
      e p (fun y : R => aau eta y) ha hab hb lX hd
      psi ell u v T' hpu hlv hpv ⟨hxT, hxA⟩ hpx hlx hT'
      (fun y hy => hR y hy.1) (fun y hy => hB y hy.1) hq'
  refine ⟨psi, lambda, u, v', G, hpu, c4G, gcO, hxG, hpG, hG, ?_, ?_, ?_⟩
  · intro y hy
    exact (show (y ∈ R ∧ aau eta y ∈ AddCircle.nV p a b) ↔
      (∃ _hy : y ∈ R, aau eta y ∈ AddCircle.nV p a b) from
        ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, hq⟩ => ⟨h, hq⟩⟩).trans (hGN y hy)
  · intro y hy
    apply Iff.trans _ (hGO y hy)
    exact ⟨fun h => ⟨h.2, h.1.1, h.1.2⟩, fun ⟨hB, hR, hq⟩ => ⟨⟨hR, hq⟩, hB⟩⟩
  · intro y hy
    exact (show (y ∈ R ∧ aau eta y = (theta : C0)) ↔
      (∃ _hy : y ∈ R, aau eta y = (theta : C0)) from
        ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, hq⟩ => ⟨h, hq⟩⟩).trans (hGS y hy)
end PoincareMT.aY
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
theorem ab3V {ι : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3) (phi : C(H0, H0))
    {R : Set X0} (he : j3 e R) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < p)
    (hreg : ∀ theta ∈ ({a, b} : Set ℝ),
      bVg e R phi (theta : C0)) :
    let q := aau phi
    let N := R ∩ q ⁻¹' AddCircle.nV p a b
    IsCompact N ∧ j3 e N ∧
      frontier N = (N ∩ frontier R) ∪ (R ∩ q ⁻¹' {(a : C0), (b : C0)}) ∧
      Disjoint (R ∩ q ⁻¹' {(a : C0)}) (R ∩ q ⁻¹' {(b : C0)}) := by
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let q : C(R, C0) := (aau phi).comp
    ⟨Subtype.val, continuous_subtype_val⟩
  have hR : IsCompact R :=
    a09.of_isClosed_subset he.closed (subset_univ _)
  obtain ⟨hPL, cW⟩ := acr.koY e he hR p q
    ha hab hb (fun theta ht x hx => by
      obtain ⟨d0, ell, v, T, hd0, hv, hxT, hzero, hT, oA, _⟩ := (hreg theta ht).1 x hx
      exact ⟨d0, ell, v, T, hd0, hv, hxT, hzero, hT, oA⟩)
    (fun theta ht x hxB hx => by
      obtain ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hxT, hlx, hpx,
        hT, hTR, hTB, oA, _⟩ := (hreg theta ht).2 x hxB hx
      exact ⟨d0, psi, ell, u, v, T, hd0, hpu, hlv, hpv, hxT, hlx, hpx,
        hT, hTR, hTB, oA⟩)
  have himage (S : Set C0) : Subtype.val '' (q ⁻¹' S) =
      R ∩ aau phi ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hq⟩
      exact ⟨⟨x, hx⟩, hq, rfl⟩
  rw [himage] at hPL
  rw [himage, himage] at cW
  refine ⟨?_, hPL, cW, ?_⟩
  · exact hR.inter_right
      ((AddCircle.br5 p a b).isClosed.preimage
        (aau phi).continuous)
  · apply disjoint_left.mpr
    intro x hx hy
    have hcoe : (a : C0) = (b : C0) := hx.2.symm.trans hy.2
    have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
    have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith
    exact (ne_of_lt hab) ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp hcoe)
private theorem rrp {Z : Set C0} (hZ : Z.Finite)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ p) (hlt : lo < hi) :
    ∃ t ∈ Ioo lo hi, (t : C0) ∉ Z := by
  have hinj : InjOn (fun t : ℝ => (t : C0)) (Ioo lo hi) := by
    intro x hx y hy hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (show x ∈ Ico 0 (0 + p) by constructor <;> linarith [hx.1, hx.2])
      (show y ∈ Ico 0 (0 + p) by constructor <;> linarith [hy.1, hy.2])).mp hxy
  obtain ⟨_, ⟨t, ht, rfl⟩, htZ⟩ := ((Ioo_infinite hlt).image hinj).exists_notMem_finite hZ
  exact ⟨t, ht, htZ⟩
theorem ab3W {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      let q := aau phi
      let N := R ∩ q ⁻¹' AddCircle.nV p a b
      IsCompact N ∧ j3 e N ∧
      frontier N = (N ∩ frontier R) ∪ (R ∩ q ⁻¹' {(a : C0), (b : C0)}) ∧
      Disjoint (R ∩ q ⁻¹' {(a : C0)}) (R ∩ q ⁻¹' {(b : C0)}) ∧
      ∀ theta ∈ ({a, b} : Set ℝ),
        bVg e R phi (theta : C0) := by
  obtain ⟨Z, hZ, l7⟩ :=
    ab3N e d hd phi jw he
  obtain ⟨a, ha, haZ⟩ := rrp hZ
    (by norm_num : (0 : ℝ) ≤ p / 4) (by norm_num : p / 3 ≤ p) (by norm_num)
  obtain ⟨b, hb, hbZ⟩ := rrp hZ
    (by norm_num : (0 : ℝ) ≤ 2 * p / 3) (by norm_num : 3 * p / 4 ≤ p) (by norm_num)
  have ha0 : 0 < a := by linarith [ha.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have hbp : b < p := by linarith [hb.2]
  have hreg (theta : ℝ) (lX : theta ∈ ({a, b} : Set ℝ)) :
      bVg e R phi (theta : C0) := by
    rcases lX with rfl | rfl
    · exact l7 _ haZ
    · exact l7 _ hbZ
  obtain ⟨hcompact, hPL, cW, hdis⟩ :=
    ab3V e phi he ha0 hab hbp hreg
  exact ⟨a, ha, b, hb, hcompact, hPL, cW, hdis, hreg⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem b3K (phi : C(H, H)) (c : C) :
    Qd (v7 phi c) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : CompactSpace R := isCompact_iff_compactSpace.mp
    (bDR (Fin 1) (Fin 2) L)
  exact ((isClosed_singleton.preimage ((aZi phi).continuous.comp
    (aoO (Fin 1) (Fin 2) L).continuous)).isCompact).image continuous_subtype_val
theorem ko5 (phi : C(H, H)) (c : C)
    (F : (ContinuousMap.id H).HomotopyRel phi (agD (Fin 1) (Fin 2) L)) :
    (v7 phi c).Nonempty := by
  let b : Metric.closedBall (0 : Fin 1 → ℝ) 1 := ⟨fun _ => 1, by simp⟩
  obtain ⟨x, _, _, hx⟩ := rnm phi F b (by simp [b]) c
  let E := aoO (Fin 1) (Fin 2) L
  refine ⟨E.symm x, (beJ phi c (E.symm x)).mpr ?_⟩
  rwa [E.apply_symm_apply]
end PoincareMT.aY.acr
end
section
open Set
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem bRh (phi : C(H, H)) (a b : ℝ) :
    Qd (wQ phi a b) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  let : CompactSpace R := isCompact_iff_compactSpace.mp
    (bDR (Fin 1) (Fin 2) L)
  let q : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  exact ((AddCircle.br5 p a b).isClosed.preimage q.continuous).isCompact.image
    continuous_subtype_val
theorem abY9
    (phi : C(H, H)) {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    {x : X} (hx : x ∈ interior R) :
    x ∈ interior (wQ phi a b) ↔
      aT3 phi x ∈ interior (AddCircle.nV p a b) := by
  have hxR : x ∈ R := interior_subset hx
  have hxB : x ∉ frontier R := fun h => disjoint_left.mp disjoint_interior_frontier hx h
  have hmem : x ∈ wQ phi a b ↔
      aT3 phi x ∈ AddCircle.nV p a b := by
    rw [ejh]
    exact and_iff_right hxR
  have hf : x ∈ frontier (wQ phi a b) ↔
      aT3 phi x ∈ frontier (AddCircle.nV p a b) := by
    rw [cW, AddCircle.d0i p ha hab.le hb,
      bpG, bpG]
    simp only [mem_union, mem_inter_iff, hxB, and_false, false_or, mem_preimage,
      hxR, true_and, mem_singleton_iff, mem_insert_iff]
  rw [← self_sdiff_frontier (wQ phi a b),
    ← self_sdiff_frontier (AddCircle.nV p a b)]
  exact and_congr hmem (not_congr hf)
theorem rpm
    (phi : C(H, H)) {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C))) :
    ∀ x ∈ interior R, x ∈ wQ phi b (a + p) ↔ x ∈ (interior (wQ phi a b))ᶜ := by
  intro x hx
  rw [ejh, ← gX0 p ha hab hb]
  change (x ∈ R ∧ aT3 phi x ∉ interior (AddCircle.nV p a b)) ↔ _
  rw [and_iff_right (interior_subset hx)]
  exact (not_congr (abY9 phi ha hab hb cW hx)).symm
end PoincareMT.aY.acr
end
section
open Set
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
theorem abZe (a b : ℝ) :
    AddCircle.nV p (a + p) (b + p) = AddCircle.nV p a b := by
  ext z
  constructor
  · rintro ⟨t, ht, htz⟩
    refine ⟨t - p, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    change ((t - p : ℝ) : AddCircle p) = z
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    exact htz
  · rintro ⟨t, ht, htz⟩
    exact ⟨t + p, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      (AddCircle.coe_add_period p t).trans htz⟩
theorem kph (phi : C(H, H)) (a b : ℝ) :
    wQ phi (a + p) (b + p) = wQ phi a b := by
  rw [ejh, ejh, abZe]
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem roO
    {α : Type*} (e : α → Qa X V3)
    (phi psi : C(H, H)) {K : Set X} (hK : IsClosed K) (hKR : K ⊆ interior R)
    (nT : ∀ z : H,
      ((aoO (Fin 1) (Fin 2) L).symm z : X) ∉ K → psi z = phi z)
    (u v : ℝ) (theta : C) {x : X} (hx : x ∈ frontier R)
    (lC : ∃ (ell lambda : V3 →ᴬ[ℝ] ℝ) (w t : V3)
        (G : Qa X V3),
      ell.contLinear w = 1 ∧ ell.contLinear t = 0 ∧ lambda.contLinear t = 1 ∧
      x ∈ G.source ∧ ell (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ wQ phi u v ↔ 0 ≤ ell (G y)) ∧
      (∀ y ∈ G.source, y ∈ wQ phi u v ∩ frontier R ↔
        ell (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source, y ∈ v7 phi theta ↔
        ell (G y) = 0 ∧ lambda (G y) ≤ 0) :
    ∃ (ell lambda : V3 →ᴬ[ℝ] ℝ) (w t : V3) (G : Qa X V3),
      ell.contLinear w = 1 ∧ ell.contLinear t = 0 ∧ lambda.contLinear t = 1 ∧
      x ∈ G.source ∧ ell (G x) = 0 ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ wQ psi u v ↔ 0 ≤ ell (G y)) ∧
      (∀ y ∈ G.source, y ∈ wQ psi u v ∩ frontier R ↔
        ell (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
      ∀ y ∈ G.source, y ∈ v7 psi theta ↔
        ell (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  have hxK : x ∈ Kᶜ := fun h => hx.2 (hKR h)
  obtain ⟨ell, lambda, w, t, G, hw, het, hlt, hxG, hz, hG, abC, hold, zW⟩ := lC
  refine ⟨ell, lambda, w, t, G.restrOpen Kᶜ hK.isOpen_compl,
    hw, het, hlt, ⟨hxG, hxK⟩, hz, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (e i).blG G (hG i) hK.isOpen_compl
  · intro y hy
    exact (rpn phi psi nT u v y hy.2).trans (abC y hy.1)
  · intro y hy
    exact (and_congr_left (fun _ =>
      rpn phi psi nT u v y hy.2)).trans (hold y hy.1)
  · intro y hy
    exact (kpm phi psi nT theta y hy.2).trans
      (zW y hy.1)
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abVt
    {α : Type*} {e : α → Qa X V3}
    (phi : C(H, H)) {u v : ℝ} {theta : C}
    (he : j3 e (wQ phi u v))
    (hSF : v7 phi theta ⊆ frontier (wQ phi u v))
    (hpi : ∀ x : v7 phi theta,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSF) x))
    (D : C(unitInterval × v7 phi theta, v7 phi theta))
    (hzero : ∀ x, D (0, x) = x)
    (aas : ∀ t, MapsTo (fun x => D (t, x))
      {x : v7 phi theta | (x : X) ∉ frontier R}
      {x : v7 phi theta | (x : X) ∉ frontier R})
    (j6 : ∀ x, (D (1, x) : X) ∉ frontier R)
    (hMF : v7 phi theta \ frontier R ⊆ frontier (wQ phi u v))
    (hker : ∀ x : ↥(v7 phi theta \ frontier R),
      ∀ c : FundamentalGroup ↥(v7 phi theta \ frontier R) x,
        FundamentalGroup.map
          (ContinuousMap.inclusion (hMF.trans he.closed.frontier_subset)) x c = 1 →
        FundamentalGroup.map (ContinuousMap.inclusion hMF) x c = 1) :
    ∃ hSN : v7 phi theta ⊆ wQ phi u v,
      ∀ x : v7 phi theta,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) := by
  let A : Set (v7 phi theta) := {x | (x : X) ∉ frontier R}
  let M := v7 phi theta \ frontier R
  let E : A ≃ₜ M := {
    toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
    invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let hSN := hSF.trans he.closed.frontier_subset
  let f := ContinuousMap.inclusion hSN
  let g := ContinuousMap.inclusion hSF
  refine ⟨hSN, fun x => abVu f g D hzero aas j6 hpi ?_ x⟩
  intro y c hc
  let k : C(A, M) := ⟨E, E.continuous⟩
  have hk : FundamentalGroup.map
      (ContinuousMap.inclusion (hMF.trans he.closed.frontier_subset)) (E y)
        (FundamentalGroup.map k y c) = 1 := by
    exact (FundamentalGroup.map_comp_apply k
      (ContinuousMap.inclusion (hMF.trans he.closed.frontier_subset)) y c).symm.trans hc
  have h := hker (E y) (FundamentalGroup.map k y c) hk
  exact (FundamentalGroup.map_comp_apply k (ContinuousMap.inclusion hMF) y c).trans h
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "C" => AddCircle (4 * (128 : ℝ))
theorem abUG (phi : C(H, H)) (w : C(X, ℝ)) (x : H) :
    aZi (c5U phi w) x = aZi phi x +
      ((w ((aoO (Fin 1) (Fin 2) L).symm x : X)) : C) :=
  congrArg Prod.snd (rnq _ _)
theorem koW (phi : C(H, H)) (w : C(X, ℝ)) (x : R) :
    aT3 (c5U phi w) x = aT3 phi x + (w x : C) := by
  rw [dhQ, dhQ, abUG,
    Homeomorph.symm_apply_apply]
theorem abUH (phi : C(H, H)) (w : C(X, ℝ)) :
    c5U phi w ⁻¹' B = phi ⁻¹' B := by
  ext x
  rfl
noncomputable def rnr (phi : C(H, H)) (w : C(X, ℝ))
    (hw : ∀ x ∈ frontier R, w x = 0) : phi.HomotopyRel (c5U phi w) B where
  toFun z := dvb
    ((z.1 : ℝ) * w ((aoO (Fin 1) (Fin 2) L).symm z.2 : X), phi z.2)
  continuous_toFun := by fun_prop
  map_zero_left x := by
    change dvb ((0 : ℝ) * _, phi x) = phi x
    rw [zero_mul, koX]
  map_one_left x := by
    change dvb ((1 : ℝ) * _, phi x) = dvb (_, phi x)
    rw [one_mul]
  prop' := by
    intro t x hx
    have cW : ((aoO (Fin 1) (Fin 2) L).symm x : X) ∈ frontier R := by
      apply (Set.ext_iff.mp (eja (Fin 1) (Fin 2) L)
        ((aoO (Fin 1) (Fin 2) L).symm x)).mp
      change aoO (Fin 1) (Fin 2) L
        ((aoO (Fin 1) (Fin 2) L).symm x) ∈ B
      rwa [Homeomorph.apply_symm_apply]
    change dvb ((t : ℝ) * w _, phi x) = phi x
    rw [hw _ cW, mul_zero, koX]
theorem rns
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (w : C(X, ℝ))
    (blT : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    (hw : ∀ x ∈ frontier R, w x = 0) :
    aa8 e d (acD (Fin 1) (Fin 2) L (c5U phi w)) ∧
      Nonempty (phi.HomotopyRel (c5U phi w) B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel (c5U phi w) B) ∧
      c5U phi w ⁻¹' B = phi ⁻¹' B :=
  ⟨abUI hd jw w blT, ⟨rnr phi w hw⟩,
    ⟨F.trans (rnr phi w hw)⟩, abUH phi w⟩
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : Fin 1 → ℝ) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
noncomputable def dhR (phi : C(H, H)) (theta : C) :
    C(v7 phi theta, D × C) where
  toFun x := (aKy
    (phi (aoO (Fin 1) (Fin 2) L
      ⟨x.val, bw0 phi theta x.property⟩))).1
  continuous_toFun := by fun_prop
theorem abUK (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (x : ↥(v7 phi theta ∩ frontier R)) :
    dhR phi theta ⟨x.val, x.property.1⟩ =
      (dhS phi theta F x : D × C) := by
  let y : R := ⟨x.val, bw0 phi theta x.property.1⟩
  let E := aoO (Fin 1) (Fin 2) L
  have hy : E y ∈ B :=
    (Set.ext_iff.mp (eja (Fin 1) (Fin 2) L) y).mpr
      x.property.2
  have hfix : phi (E y) = E y := (F.apply_one (E y)).symm.trans (F.eq_fst 1 hy)
  change (aKy (phi (E y))).1 =
    (aKy (E y)).1
  rw [hfix]
theorem m7Q (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1)
    (c : C) :
    dhR phi theta (aU9 phi theta F b hb c) = (b, c) := by
  let z : dJY := ⟨(b, c), hb⟩
  have h := abUK phi theta F ((dhS phi theta F).symm z)
  exact h.trans (congrArg Subtype.val ((dhS phi theta F).apply_symm_apply z))
theorem rnx (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (x : v7 phi theta)
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) x)) :
    Function.Injective (FundamentalGroup.map (dhR phi theta) x) := by
  let inc : C(v7 phi theta, R) :=
    ContinuousMap.inclusion (bw0 phi theta)
  let E : C(R, H) := aoO (Fin 1) (Fin 2) L
  let coords : C(H, (D × C) × C) := aKy
  let bwC : C(D × C, (D × C) × C) :=
    ⟨fun y => (y, theta), continuous_id.prodMk continuous_const⟩
  have xg : bwC.comp (dhR phi theta) =
      coords.comp (phi.comp (E.comp inc)) := by
    apply ContinuousMap.ext
    intro y
    apply Prod.ext
    · rfl
    · exact ((beJ phi theta (inc y)).mp y.property).symm
  have hinc : Function.Injective (FundamentalGroup.map inc x) := by
    have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X)) =
        (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)).comp inc := rfl
    rw [heq, FundamentalGroup.map_comp] at hinj
    exact Function.Injective.of_comp hinj
  have kL : Function.Injective
      (FundamentalGroup.map (coords.comp (phi.comp (E.comp inc))) x) := by
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    exact (aKy.bjn _).injective.comp
      ((F.eji _).1.comp
        (((aoO (Fin 1) (Fin 2) L).bjn _).injective.comp hinc))
  rw [← xg, FundamentalGroup.map_comp] at kL
  exact Function.Injective.of_comp kL
theorem abUL
    (phi : C(H, H)) (theta : C) (F : (ContinuousMap.id H).HomotopyRel phi B)
    (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) (c : C)
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(v7 phi theta, X))
      (aU9 phi theta F b hb c))) :
    Function.Bijective (FundamentalGroup.map (aU9 phi theta F b hb) c) := by
  have xg : (dhR phi theta).comp (aU9 phi theta F b hb) =
      (⟨fun z : C => (b, z), continuous_const.prodMk continuous_id⟩ : C(C, D × C)) := by
    apply ContinuousMap.ext
    intro z
    exact m7Q phi theta F b hb z
  have hcomp : Function.Bijective (FundamentalGroup.map
      ((dhR phi theta).comp (aU9 phi theta F b hb)) c) := by
    rw [xg]
    exact abUM b c
  rw [FundamentalGroup.map_comp] at hcomp
  refine ⟨abUN phi theta F b hb c, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := hcomp.2 (FundamentalGroup.map (dhR phi theta)
    (aU9 phi theta F b hb c) y)
  exact ⟨z, rnx phi theta F _ hinj hz⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Q" => aKy
theorem abXI {ι : Type*}
    {e : ι → Qa X V3} {D S : Set X}
    (b : adW e D S) (f : C(X, H))
    (boundary : C({x : D | (x : X) ∈ S}, ℝ))
    (fq : ∀ x : {x : D | (x : X) ∈ S},
      (boundary x : C) = (Q (f x)).2)
    (lower upper : ℝ) (horder : lower ≤ upper)
    (cFa : ∀ x, boundary x ∈ Icc lower upper) :
    ∃ (g : C(X, H)) (T : f.HomotopyRel g (interior D)ᶜ),
      (∀ (t : unitInterval) (x : X), (Q (T (t, x))).1 = (Q (f x)).1) ∧
      (∀ x : X, g x = f x ∨ g x = dJ7 lower (f x) ∨
        g x = dJ7 upper (f x)) ∧
    ∀ x ∈ D, (Q (g x)).2 ∈ ((↑) : ℝ → C) '' Icc lower upper := by
  classical
  let h := (Homeomorph.refl (Fin 1 → ℝ)).prodCongr (aHc (Fin 2))
  let : T2Space X := h.isEmbedding.t2Space
  let u : C(D, H) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨v, W, dEW, iZO, e4P⟩ :=
    abXJ b u boundary fq lower upper horder cFa
  let outer : C(unitInterval × X, H) := f.comp ⟨Prod.snd, continuous_snd⟩
  obtain ⟨G, aWl, anQ⟩ := ContinuousMap.e4J
    b.isCompact.isClosed W.toHomotopy.toContinuousMap outer (by
      intro t x hx
      have hxS : (x : X) ∈ S := by rwa [b.frontier_eq] at hx
      exact W.eq_fst t hxS)
  let g : C(X, H) := ⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hzero (x : X) : G (0, x) = f x := by
    by_cases hx : x ∈ D
    · exact (aWl 0 ⟨x, hx⟩).trans (W.apply_zero ⟨x, hx⟩)
    · exact anQ 0 x (fun h => hx (interior_subset h))
  let T : f.HomotopyRel g (interior D)ᶜ := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := hzero
    map_one_left := fun _ => rfl
    prop' := fun t x hx => anQ t x hx }
  have hg (x : D) : g x = v x := (aWl 1 x).trans (W.apply_one x)
  refine ⟨g, T, ?_, ?_, ?_⟩
  · intro t x
    change (Q (G (t, x))).1 = _
    by_cases hx : x ∈ D
    · rw [aWl t ⟨x, hx⟩]
      exact dEW t ⟨x, hx⟩
    · rw [anQ t x (fun h => hx (interior_subset h))]
      rfl
  · intro x
    by_cases hx : x ∈ D
    · rw [hg ⟨x, hx⟩]
      exact iZO ⟨x, hx⟩
    · exact Or.inl (anQ 1 x (fun h => hx (interior_subset h)))
  · intro x hx
    rw [hg ⟨x, hx⟩]
    exact e4P ⟨x, hx⟩
end PoincareMT.aY.acr
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "D" => closedBall (0 : Fin 1 → ℝ) 1
local notation "C" => AddCircle (4 * (128 : ℝ))
def aQb (side : Bool) : D :=
  ⟨fun _ => if side then 1 else -1, by cases side <;> simp⟩
theorem beK (side : Bool) :
    ‖(aQb side : Fin 1 → ℝ)‖ = 1 := by
  cases side <;> simp [aQb]
theorem abZA : Function.Injective aQb := by
  intro a b h
  have h0 := congrArg (fun z : D => z.val 0) h
  cases a <;> cases b
  · rfl
  · norm_num [aQb] at h0
  · norm_num [aQb] at h0
  · rfl
theorem abZB (b : D) (hb : ‖(b : Fin 1 → ℝ)‖ = 1) :
    ∃ side, b = aQb side := by
  have hconst : (b : Fin 1 → ℝ) = fun _ => b.val 0 := by
    funext i
    exact congrArg b.val (Subsingleton.elim i 0)
  have hn : |b.val 0| = 1 := by
    rw [hconst, pi_norm_const, Real.norm_eq_abs] at hb
    exact hb
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with hp | hm
  · refine ⟨true, Subtype.ext ?_⟩
    simpa [aQb, hp] using hconst
  · refine ⟨false, Subtype.ext ?_⟩
    simpa [aQb, hm] using hconst
def cp4 (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) :
    Set ↥(v7 phi theta ∩ frontier R) :=
  {x | ((dhS phi theta F x : D × C)).1 = b}
theorem rnN (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D) :
    IsClopen (cp4 phi theta F b) := by
  let E := {a : D | ‖(a : Fin 1 → ℝ)‖ = 1}
  let : Finite E := (rpv (by simp : Fintype.card (Fin 1) = 1)).to_subtype
  let : DiscreteTopology E := Finite.instDiscreteTopology
  let label : ↥(v7 phi theta ∩ frontier R) → E := fun x =>
    ⟨(dhS phi theta F x).val.1,
      (dhS phi theta F x).property⟩
  have hc : Continuous label := by fun_prop
  exact (isClopen_discrete {a : E | (a : D) = b}).preimage hc
noncomputable def eEl (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) (b : D)
    (hb : ‖(b : Fin 1 → ℝ)‖ = 1) : C ≃ₜ cp4 phi theta F b where
  toFun c := ⟨(dhS phi theta F).symm ⟨(b, c), hb⟩, by
    simp [cp4]⟩
  invFun x := (dhS phi theta F x.val).val.2
  left_inv c := by simp
  right_inv x := by
    apply Subtype.ext
    apply (dhS phi theta F).injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    exact Prod.ext x.property.symm rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem abZC (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) {b b' : D} (hbb : b ≠ b') :
    Disjoint (cp4 phi theta F b) (cp4 phi theta F b') := by
  apply disjoint_left.mpr
  intro x hx hx'
  exact hbb (hx.symm.trans hx')
theorem rpw (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    (⋃ side : Bool, cp4 phi theta F (aQb side)) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨side, kH⟩ := abZB
    (dhS phi theta F x).val.1
    (dhS phi theta F x).property
  exact mem_iUnion.mpr ⟨side, kH⟩
theorem abZx (phi : C(H, H)) (theta : C)
    (F : (ContinuousMap.id H).HomotopyRel phi B) :
    Pairwise (fun a b : Bool => Disjoint
      (cp4 phi theta F (aQb a))
      (cp4 phi theta F (aQb b))) := by
  intro a b hab
  exact abZC phi theta F (fun h => hab
    (abZA h))
end PoincareMT.aY.acr
end
section
open Set Metric Geometry amA
namespace PoincareMT.aY.acr
open dO.Annuli
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem abYO (S : Set E) (x : S) :
    ∃ c : Qa (S × Ico (0 : ℝ) 1) (aU5 true S),
      aeM x ∈ c.source ∧
        ∀ y, aeM y ∈ c.source → (c (aeM y) : E × ℝ) = ((y : E), 0) := by
  let D := aU5 true S
  let W : TopologicalSpace.Opens D :=
    ⟨{z | (z : E × ℝ).2 < 1}, isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const⟩
  have hnormal (z : W) : (1 - (z.val : E × ℝ).2)⁻¹ • (z.val : E × ℝ).1 ∈ S := by
    obtain ⟨y, hy, r, hr, heq⟩ := (eDu true S z.val).mp z.val.property
    have ht : (z.val : E × ℝ).2 < 1 := z.property
    rw [heq] at ht
    have hr0 : r ≠ 0 := by simp only [a6a, if_true, one_mul] at ht; linarith
    rw [heq]
    simpa only [a6a, if_true, one_mul, Prod.fst, Prod.snd, sub_sub_cancel,
      smul_smul, inv_mul_cancel₀ hr0, one_smul] using hy
  have ju (z : D) : 0 ≤ (z : E × ℝ).2 := by
    obtain ⟨y, hy, r, hr, heq⟩ := (eDu true S z).mp z.property
    rw [heq]
    simp only [a6a, if_true, one_mul]
    linarith [hr.2]
  have hden (z : W) : 1 - (z.val : E × ℝ).2 ≠ 0 := by
    have ht : (z.val : E × ℝ).2 < 1 := z.property
    linarith
  let F : (S × Ico (0 : ℝ) 1) ≃ₜ W := {
    toFun := fun z => ⟨⟨((1 - (z.2 : ℝ)) • (z.1 : E), (z.2 : ℝ)),
      (eDu true S _).mpr
        ⟨z.1, z.1.property, 1 - (z.2 : ℝ), ⟨by linarith [z.2.property.2], by linarith [z.2.property.1]⟩,
          by simp [a6a]⟩⟩, z.2.property.2⟩
    invFun := fun z => (⟨_, hnormal z⟩, ⟨(z.val : E × ℝ).2, ju z.val, z.property⟩)
    left_inv := by
      intro z
      apply Prod.ext
      · apply Subtype.ext
        change (1 - (z.2 : ℝ))⁻¹ • ((1 - (z.2 : ℝ)) • (z.1 : E)) = z.1
        rw [smul_smul, inv_mul_cancel₀ (by linarith [z.2.property.2]), one_smul]
      · rfl
    right_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · change (1 - (z.val : E × ℝ).2) •
          ((1 - (z.val : E × ℝ).2)⁻¹ • (z.val : E × ℝ).1) = (z.val : E × ℝ).1
        rw [smul_smul, mul_inv_cancel₀ (hden z), one_smul]
      · rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := by
      have hz : Continuous (fun z : W => (z.val : E × ℝ)) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (((continuous_const.sub (continuous_snd.comp hz)).inv₀ hden).smul
        (continuous_fst.comp hz)).subtype_mk _ |>.prodMk
          ((continuous_snd.comp hz).subtype_mk _) }
  let iW := W.openPartialHomeomorphSubtypeCoe ⟨F (aeM x)⟩
  let c := F.toOpenPartialHomeomorph.trans iW
  have hc : c.source = univ := by
    simp only [c, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      show iW.source = univ from rfl, preimage_univ, inter_univ]
  refine ⟨c, hc.symm ▸ mem_univ _, ?_⟩
  intro y _
  change ((1 - (0 : ℝ)) • (y : E), (0 : ℝ)) = ((y : E), 0)
  simp only [sub_zero, one_smul]
theorem abYP
    {S : Set E} (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ S) (kN : gamma.f8) :
    Qf (aU5 true S) := by
  obtain ⟨_, A, _, qN3, bz7, H, _, _⟩ := f9F true gamma kN
  let : ContractibleSpace A := qN3.contractibleSpace (bz7.mono interior_subset)
  exact H.toHomotopyEquiv.simplyConnectedSpace
theorem rpe
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hKp : Qg K.space)
    (gamma : sphere (0 : Fin 2 → ℝ) 1 ≃ₜ L.space) (kN : gamma.f8)
    (b : L.space)
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (SimplicialComplex.zV hLK)) b))
    (hlocal : ∀ x : L.space,
      ∃ c : Qa (L.space × Ico (0 : ℝ) 1) K.space,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source →
            c (aeM a) = Set.inclusion (SimplicialComplex.zV hLK) a) :
    Qf ((fun x : E => (x, (0 : ℝ))) '' K.space ∪ aU5 true L.space) := by
  let N : Set (E × ℝ) := K.space ×ˢ ({0} : Set ℝ)
  let D := aU5 true L.space
  have hKc := K.adC hK
  have hLc := L.adC (hK.subset hLK)
  have hND : N ∩ D = L.space ×ˢ ({0} : Set ℝ) := by
    apply Subset.antisymm
    · intro z hz
      exact (eh7 true L.space).subset ⟨hz.2, mem_univ _, hz.1.2⟩
    · intro z hz
      exact ⟨⟨SimplicialComplex.zV hLK hz.1, hz.2⟩,
        ((eh7 true L.space).symm.subset hz).1⟩
  let HK : N ≃ₜ K.space := {
    toFun := fun x => ⟨x.val.1, x.property.1⟩
    invFun := fun x => ⟨(x, 0), x.property, rfl⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl x.property.2.symm)
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  let HB : ↥(N ∩ D) ≃ₜ L.space := {
    toFun := fun x => ⟨x.val.1, (hND.subset x.property).1⟩
    invFun := fun x => ⟨(x, 0), hND.symm.subset ⟨x.property, rfl⟩⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl (hND.subset x.property).2.symm)
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ }
  have hNp : Qg N := by
    let : PathConnectedSpace K.space := isPathConnected_iff_pathConnectedSpace.mp hKp
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (gc5 HK.symm.toHomotopyEquiv)
  have hLp : Qg L.space := by
    have hs : Qg (sphere (0 : Fin 2 → ℝ) 1) :=
      isPathConnected_sphere (by simp) _ (by norm_num)
    let : PathConnectedSpace (sphere (0 : Fin 2 → ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp hs
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (gc5 gamma.toHomotopyEquiv)
  have hWp : Qg (N ∩ D) := by
    let : PathConnectedSpace L.space := isPathConnected_iff_pathConnectedSpace.mp hLp
    exact isPathConnected_iff_pathConnectedSpace.mpr
      (gc5 HB.symm.toHomotopyEquiv)
  have cE8 : ∀ x : ↥(N ∩ D),
      ∃ c : Qa (↥(N ∩ D) × Ico (0 : ℝ) 1) N,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_left a := by
    intro x
    obtain ⟨c, hx, hc⟩ := hlocal (HB x)
    let H := HB.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
    refine ⟨(H.transOpenPartialHomeomorph c).transHomeomorph HK.symm, hx, ?_⟩
    intro a ha
    change HK.symm (c (aeM (HB a))) = Set.inclusion inter_subset_left a
    rw [hc (HB a) ha]
    apply HK.injective
    rw [HK.apply_symm_apply]
    rfl
  have abYQ : ∀ x : ↥(N ∩ D),
      ∃ c : Qa (↥(N ∩ D) × Ico (0 : ℝ) 1) D,
        aeM x ∈ c.source ∧
          ∀ a, aeM a ∈ c.source → c (aeM a) = Set.inclusion inter_subset_right a := by
    intro x
    obtain ⟨c, hx, hc⟩ := abYO L.space (HB x)
    let H := HB.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1))
    refine ⟨H.transOpenPartialHomeomorph c, hx, ?_⟩
    intro a ha
    apply Subtype.ext
    change (c (aeM (HB a)) : E × ℝ) = (a : E × ℝ)
    rw [hc (HB a) ha]
    exact Prod.ext rfl (hND.subset a.property).2.symm
  let b' : ↥(N ∩ D) := HB.symm b
  have hgen : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : N ∩ D ⊆ N)) b') := by
    let bN : N := ContinuousMap.inclusion (inter_subset_left : N ∩ D ⊆ N) b'
    intro a
    obtain ⟨z, hz⟩ := dhW (FundamentalGroup.map (⟨HK, HK.continuous⟩ : C(N, K.space)) bN a)
    obtain ⟨d, hd⟩ := (FundamentalGroup.dgG HB.toHomotopyEquiv b').2 z
    refine ⟨d, ?_⟩
    apply (FundamentalGroup.dgG HK.toHomotopyEquiv bN).1
    change FundamentalGroup.map (⟨HK, HK.continuous⟩ : C(N, K.space))
      (ContinuousMap.inclusion (inter_subset_left : N ∩ D ⊆ N) b')
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : N ∩ D ⊆ N)) b' d) = _
    rw [← FundamentalGroup.map_comp_apply]
    change FundamentalGroup.map
      ((ContinuousMap.inclusion (SimplicialComplex.zV hLK)).comp
        (⟨HB, HB.continuous⟩ : C(↥(N ∩ D), L.space))) b' d = _
    rw [FundamentalGroup.map_comp_apply]
    exact (congrArg (FundamentalGroup.map
      (ContinuousMap.inclusion (SimplicialComplex.zV hLK)) b) hd).trans hz
  have hcap : Qf (N ∪ D) := abYM
    (hKc.isClosed.prod isClosed_singleton)
    (f9F true gamma kN).isCompact.isClosed
    (hND.symm ▸ hLc.prod isCompact_singleton) hNp
    (abYP gamma kN) hWp b' hgen cE8 abYQ
  have adH : (fun x : E => (x, (0 : ℝ))) '' K.space = N := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, rfl⟩
    · intro hx
      exact ⟨x.1, hx.1, Prod.ext rfl hx.2.symm⟩
  rwa [adH]
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
theorem aa8.rpI {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (w : C(X0, ℝ))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    {U : Set X0} (hzero : ∀ x, x ∉ U → w x = 0) :
    ∃ G : C(unitInterval × X0, X0),
      (∀ (t : unitInterval) (x : X0), G (t, x) =
        bzv ((t : ℝ) * w x, q5 phi x)) ∧
      (∀ x, G (0, x) = q5 phi x) ∧
      (∀ (t : unitInterval) (x : X0), x ∉ U → G (t, x) = q5 phi x) ∧
      (∀ x, (Q0 (G (1, x))).2 = rG phi x + (w x : C0)) ∧
      let g : C(X0, X0) := ⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩
      aa8 e d
        (acD (Fin 0) (Fin 3) L0 (bda g)) ∧
        Nonempty (phi.HomotopyRel (bda g) B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel (bda g) B0) := by
  let G : C(unitInterval × X0, X0) :=
    ⟨fun z => bzv
      ((z.1 : ℝ) * w z.2, q5 phi z.2),
      bzv.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).mul (w.continuous.comp continuous_snd)).prodMk
          ((q5 phi).continuous.comp continuous_snd))⟩
  have aoQ (x : X0) : G (0, x) = q5 phi x := by
    change bzv ((0 : ℝ) * w x, q5 phi x) = _
    rw [zero_mul, gX1]
  have dKa (x : X0) : G (1, x) =
      bzv (w x, q5 phi x) := by
    change bzv ((1 : ℝ) * w x, q5 phi x) = _
    rw [one_mul]
  refine ⟨G, fun _ _ => rfl, aoQ, ?_, ?_, ?_⟩
  · intro t x hx
    change bzv ((t : ℝ) * w x, q5 phi x) = _
    rw [hzero x hx, mul_zero, gX1]
  · intro x
    rw [dKa, fyi]
    rfl
  · refine ⟨?_, ⟨cdv phi G aoQ⟩,
      ⟨F.trans (cdv phi G aoQ)⟩⟩
    rw [dKb]
    let g : C(X0, X0) := ⟨fun x => bzv (w x, q5 phi x),
      bzv.continuous.comp
        (w.continuous.prodMk (q5 phi).continuous)⟩
    have hgeq : (⟨fun x => G (1, x),
        G.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(X0, X0)) = g :=
      ContinuousMap.ext dKa
    rw [hgeq]
    exact abZZ hd jw w hw
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.cdw
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
open Classical in
theorem acBt {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (he0 : j3 e ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b))
    (boM : frontier ((rG phi) ⁻¹'
      AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)}) :
        let f := q5 phi
        let Q := afz.trans ahg
        let q := rG phi
        let R := q ⁻¹' AddCircle.nV (4 * 16) a b
        let S := q ⁻¹' {(a : C0), (b : C0)}
        IsCompact (q ⁻¹' {(a : C0)}) ∧ (q ⁻¹' {(a : C0)}).Nonempty ∧
        IsCompact (q ⁻¹' {(b : C0)}) ∧ (q ⁻¹' {(b : C0)}).Nonempty ∧
        Disjoint (q ⁻¹' {(a : C0)}) (q ⁻¹' {(b : C0)}) ∧
        IsCompact R ∧ j3 e R ∧ frontier R = S ∧
        IsCompact (interior R)ᶜ ∧ j3 e (interior R)ᶜ ∧
        frontier (interior R)ᶜ = S ∧
        (interior R).Nonempty ∧ (interior (interior R)ᶜ).Nonempty ∧
        ∃ eta : ℝ, 0 < eta ∧ 0 < a - 2 * eta ∧
          a + 2 * eta < b - 2 * eta ∧ b + 2 * eta < 4 * 16 ∧
          ∀ U0 : Set X0, IsOpen U0 → S ⊆ U0 →
            ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
              (HB : L.space ≃ₜ frontier R) (c : (s → ℝ × V3) × ℝ → X0),
              L.faces.Finite ∧
              e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
              Topology.IsEmbedding
                (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => c z) ∧
              (∀ x : L.space, c ((x : s → ℝ × V3), 0) = HB x) ∧
              (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
                (c z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
                (c z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
                (c z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
              ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
                MapsTo c (L.space ×ˢ Icc (-delta) delta) U0 ∧
                MapsTo (fun z => q (c z)) (L.space ×ˢ Icc (-delta) delta)
                  (AddCircle.bw6 (4 * 16) (a - eta) (a + eta) ∪
                    AddCircle.bw6 (4 * 16) (b - eta) (b + eta)) ∧
                (∀ eps : ℝ, 0 < eps → eps ≤ delta →
                  IsOpen (c '' (L.space ×ˢ Ioo (-eps) eps))) ∧
                ∃ v : (s → ℝ × V3) × ℝ → ℝ,
                  ContinuousOn v (L.space ×ˢ Icc (-delta) delta) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, (v z : C0) = q (c z)) ∧
                  (∀ z ∈ L.space ×ˢ Icc (-delta) delta, v z ∈ Ioo (0 : ℝ) (4 * 16)) ∧
                  (∀ x ∈ L.space, q (c (x, 0)) ∈ ({(a : C0), (b : C0)} : Set C0)) ∧
                  (∀ x ∈ L.space,
                    (q (c (x, 0)) = (a : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - a| < eta ∧ (v (x, t) = a ↔ t = 0) ∧
                      (a ≤ v (x, t) ↔ 0 ≤ t) ∧ (a < v (x, t) ↔ 0 < t) ∧
                      (v (x, t) < a ↔ t < 0)) ∧
                    (q (c (x, 0)) = (b : C0) → ∀ t ∈ Icc (-delta) delta,
                      |v (x, t) - b| < eta ∧ (v (x, t) = b ↔ t = 0) ∧
                      (v (x, t) ≤ b ↔ 0 ≤ t) ∧ (v (x, t) < b ↔ 0 < t) ∧
                      (b < v (x, t) ↔ t < 0))) ∧
                  ∃ r : ℝ, 0 < r ∧ 2 * r < delta ∧ r < eta / 4 ∧
                    ∃ (D : C(unitInterval × X0, X0)) (w : C(unitInterval × X0, ℝ))
                      (G : C(unitInterval × X0, X0)),
                      (∀ y : X0, D (0, y) = y) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        D (t, c z) = c (z.1, aH4.move r t z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → D (t, y) = y) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        D (t, c (x, 0)) = c (x, 0)) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → D (t, c z) = c z) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        D (1, c z) = c (z.1, 0)) ∧
                      (∀ y : X0, w (0, y) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ Icc (-delta) delta →
                        w (t, c z) = (t : ℝ) *
                          (if q (c (z.1, 0)) = (a : C0) then 1 else -1) *
                            aH4.displacement r z.2) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → w (t, y) = 0) ∧
                      (∀ (t : unitInterval) (x : s → ℝ × V3), x ∈ L.space →
                        w (t, c (x, 0)) = 0) ∧
                      (∀ (t : unitInterval) (z : (s → ℝ × V3) × ℝ),
                        z ∈ L.space ×ˢ ({-delta, delta} : Set ℝ) → w (t, c z) = 0) ∧
                      (∀ (t : unitInterval) (y : X0), |w (t, y)| ≤ r) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        (q (c (z.1, 0)) = (a : C0) → w (1, c z) = z.2) ∧
                        (q (c (z.1, 0)) = (b : C0) → w (1, c z) = -z.2)) ∧
                      (∀ (t : unitInterval) (y : X0),
                        G (t, y) = bzv (w (t, y), f (D (t, y)))) ∧
                      (∀ y : X0, G (0, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∈ S → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0), y ∉ U0 → G (t, y) = f y) ∧
                      (∀ (t : unitInterval) (y : X0),
                        y ∉ c '' (L.space ×ˢ Ioo (-(2 * r)) (2 * r)) → G (t, y) = f y) ∧
                      (∀ z : (s → ℝ × V3) × ℝ, z ∈ L.space ×ˢ Icc (-r) r →
                        Q (G (1, c z)) = ((Q (f (c (z.1, 0)))).1,
                          q (c (z.1, 0)) +
                            (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0))) ∧
                      (∀ t : unitInterval,
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(a : C0)} = q ⁻¹' {(a : C0)} ∧
                        (fun y => (Q (G (t, y))).2) ⁻¹' {(b : C0)} = q ⁻¹' {(b : C0)}) ∧
                      ∃ rho : ℝ, 0 < rho ∧ rho < r ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                          (AddCircle.nV (4 * 16) (a - rho) (a + rho) ∪
                            AddCircle.nV (4 * 16) (b - rho) (b + rho)) ⊆
                          c '' (L.space ×ˢ Ioo (-r) r) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (a - rho) (a + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (a : C0)} ×ˢ
                            Icc (-rho) rho) ∧
                        (fun y => (Q (G (1, y))).2) ⁻¹'
                            AddCircle.nV (4 * 16) (b - rho) (b + rho) =
                          c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (b : C0)} ×ˢ
                            Icc (-rho) rho) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  let Q := afz.trans ahg
  let q := rG phi
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, acg⟩ :=
    acBu e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, eta, jh, din, csp, aam, ?_⟩
  intro U0 hU0 dJF
  obtain ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2⟩ := acg U0 hU0 dJF
  let W := c '' (L.space ×ˢ Ioo (-r) r)
  have hW : IsOpen W := hopen r hr (by linarith)
  have hSW : q ⁻¹' ({(a : C0), (b : C0)} : Set C0) ⊆ W := by
    intro y hy
    have auv : y ∈ frontier (q ⁻¹' AddCircle.nV (4 * 16) a b) := by
      rw [cW]
      exact hy
    obtain ⟨x, hxy⟩ := HB.surjective ⟨y, auv⟩
    refine ⟨((x : s → ℝ × V3), 0), ⟨x.property, ?_⟩, ?_⟩
    · constructor <;> linarith
    · exact (hbase x).trans (congrArg Subtype.val hxy)
  let n : C(X0, C0) := ⟨fun y => (Q (G (1, y))).2,
    continuous_snd.comp (Q.continuous.comp
      (G.continuous.comp (continuous_const.prodMk continuous_id)))⟩
  let K := n '' Wᶜ
  have hK : IsCompact K := hW.isClosed_compl.isCompact.image n.continuous
  have hKa : (a : C0) ∉ K := by
    rintro ⟨y, hy, hny⟩
    have geD : y ∈ (fun y => (Q (G (1, y))).2) ⁻¹' {(a : C0)} := hny
    rw [(ao2 1).1] at geD
    exact hy (hSW (Or.inl geD))
  have hKb : (b : C0) ∉ K := by
    rintro ⟨y, hy, hny⟩
    have geD : y ∈ (fun y => (Q (G (1, y))).2) ⁻¹' {(b : C0)} := hny
    rw [(ao2 1).2] at geD
    exact hy (hSW (Or.inr geD))
  obtain ⟨rho, jD, bQk, cHL, cAb⟩ :=
    AddCircle.achg (4 * (16 : ℝ)) hK hKa hKb hr
  have hpre : n ⁻¹'
      (AddCircle.nV (4 * 16) (a - rho) (a + rho) ∪
        AddCircle.nV (4 * 16) (b - rho) (b + rho)) ⊆ W := by
    intro y hy
    by_contra hyW
    have hny : n y ∈ K := ⟨y, hyW, rfl⟩
    rcases hy with hy | hy
    · exact disjoint_left.mp cHL hny hy
    · exact disjoint_left.mp cAb hny hy
  have acBv (z : (s → ℝ × V3) × ℝ) (hz : z ∈ L.space ×ˢ Icc (-r) r) :
      n (c z) = q (c (z.1, 0)) +
        (((if q (c (z.1, 0)) = (a : C0) then 1 else -1) * z.2 : ℝ) : C0) := by
    exact congrArg (fun z : (C0 × C0) × C0 => z.2) (cBA z hz)
  have clt (z : (s → ℝ × V3) × ℝ) (hz : z ∈ L.space ×ˢ Icc (-r) r) :
      (n (c z) ∈ AddCircle.nV (4 * 16) (a - rho) (a + rho) ↔
        q (c (z.1, 0)) = (a : C0) ∧ z.2 ∈ Icc (-rho) rho) ∧
      (n (c z) ∈ AddCircle.nV (4 * 16) (b - rho) (b + rho) ↔
        q (c (z.1, 0)) = (b : C0) ∧ z.2 ∈ Icc (-rho) rho) := by
    rw [acBv z hz]
    exact AddCircle.acg7 (4 * (16 : ℝ)) hr.le
      (by linarith) (by linarith) (by linarith) bQk.le hz.2 (ae0 z.1 hz.1)
  have duL : n ⁻¹' AddCircle.nV (4 * 16) (a - rho) (a + rho) =
      c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (a : C0)} ×ˢ
        Icc (-rho) rho) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hpre (Or.inl hy)
      have geE : z ∈ L.space ×ˢ Icc (-r) r := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
      have ngM : n (c z) ∈ AddCircle.nV (4 * 16) (a - rho) (a + rho) := by
        rw [hzy]
        exact hy
      obtain ⟨zW, htime⟩ := (clt z geE).1.mp ngM
      exact ⟨z, ⟨⟨hz.1, zW⟩, htime⟩, hzy⟩
    · rintro ⟨z, hz, rfl⟩
      have geE : z ∈ L.space ×ˢ Icc (-r) r :=
        ⟨hz.1.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact (clt z geE).1.mpr ⟨hz.1.2, hz.2⟩
  have cWr : n ⁻¹' AddCircle.nV (4 * 16) (b - rho) (b + rho) =
      c '' ({x : s → ℝ × V3 | x ∈ L.space ∧ q (c (x, 0)) = (b : C0)} ×ˢ
        Icc (-rho) rho) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hpre (Or.inr hy)
      have geE : z ∈ L.space ×ˢ Icc (-r) r := ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
      have ngM : n (c z) ∈ AddCircle.nV (4 * 16) (b - rho) (b + rho) := by
        rw [hzy]
        exact hy
      obtain ⟨zW, htime⟩ := (clt z geE).2.mp ngM
      exact ⟨z, ⟨⟨hz.1, zW⟩, htime⟩, hzy⟩
    · rintro ⟨z, hz, rfl⟩
      have geE : z ∈ L.space ×ˢ Icc (-r) r :=
        ⟨hz.1.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact (clt z geE).2.mpr ⟨hz.1.2, hz.2⟩
  exact ⟨s, L, HB, c, hL, hc, hi, hbase, hmarks,
    delta, hdelta, ct0, hcU, hcA, hopen,
    v, hvc, hval, p8, ae0, ajv,
    r, hr, oT, boA, D, w, G,
    asP, cFk, b2u, hDS, bDS, b7F, cXc, bIX,
    ara, cM9, aZh, hwS, b5C, cLD, cMH, a8M, cyn,
    bsS, aoQ, hGS, anQ, a7m, cBA, ao2,
    rho, jD, bQk, hpre, duL, cWr⟩
end PoincareMT.aY.cdw
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
local notation "J" => Icc (0 : ℝ) 1
theorem acpR
    {X ι B E : Type*} [MetricSpace X]
    [Qb B] [CompactSpace B] [PreconnectedSpace B]
    [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {R S A T Z : Set X}
    (s : oG e S) (hR : Qd R) (he : j3 e R)
    (hSR : S ⊆ interior R) {d r : Set E} (hd : c8 P2 d r)
    (j : E → X) (hj : e5 e j d) (hji : InjOn j d)
    (hjS : MapsTo j d S) (hA : IsClosed A) (hT : IsClosed T) (hZ : IsClosed Z)
    (hja : Disjoint (j '' r) A) (hjZ : Disjoint (j '' d) Z)
    (hjT : ∀ x ∈ d, j x ∈ T ↔ x ∈ r)
    (p : B × J → X) (hp : Continuous p)
    (hp0 : ∀ b, p (b,⟨0,by norm_num⟩) ∈ j '' (d \ r))
    (kZ : ∀ z, p z ∈ S ↔ (z.2 : ℝ) = 0)
    (hcover : A ⊆ S ∪ range p ∪ Z) :
    ∃ k : E → X, e5 e k d ∧ InjOn k d ∧
      MapsTo k d (interior R) ∧ EqOn k j r ∧
      Disjoint (k '' d) A ∧ (∀ x ∈ d, k x ∈ T ↔ x ∈ r) := by
  have hD : c8 P2 D Rim := by
    have h := alF.b22 (show (0 : ℝ) < 1 by norm_num)
    have hbase : alF.base 1 = D := by
      ext x
      simp only [alF.base,mem_prod,mem_Icc,mem_closedBall,
        dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
    have cW := h.aGR rfl
    rw [hbase,frontier_closedBall _ one_ne_zero] at cW
    rwa [hbase,←cW] at h
  obtain ⟨H,hH,lW⟩ := hD.buh hd
  have aNc := hH.symm
  obtain ⟨u,hu,aw6⟩ := hH
  obtain ⟨v,hv,atL⟩ := aNc
  have azI : MapsTo u D d := by
    intro x hx
    rw [←aw6 ⟨x,hx⟩]
    exact (H ⟨x,hx⟩).property
  have aBr : MapsTo v d D := by
    intro x hx
    rw [←atL ⟨x,hx⟩]
    exact (H.symm ⟨x,hx⟩).property
  have rzJ (x : P2) (hx : x ∈ D) : u x ∈ r ↔ x ∈ Rim := by
    rw [←aw6 ⟨x,hx⟩]
    exact (lW ⟨x,hx⟩).symm
  have gVv (x : E) (hx : x ∈ d) : v x ∈ Rim ↔ x ∈ r := by
    rw [←atL ⟨x,hx⟩]
    simpa only [H.apply_symm_apply] using (lW (H.symm ⟨x,hx⟩))
  have huv (x : E) (hx : x ∈ d) : u (v x) = x := by
    rw [←aw6 ⟨v x,aBr hx⟩]
    have hvx : (⟨v x,aBr hx⟩ : D) = H.symm ⟨x,hx⟩ :=
      Subtype.ext (atL ⟨x,hx⟩).symm
    rw [hvx,H.apply_symm_apply]
  have hui : InjOn u D := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aw6 ⟨x,hx⟩).trans (hxy.trans (aw6 ⟨y,hy⟩).symm))))
  have hju : e5 e (j ∘ u) D := by
    obtain ⟨L,hL,hLD,hLf⟩ := hu
    rw [←hLD]
    exact hj.afH L hL ⟨L,hL,rfl,hLf⟩
      (fun _ hx => azI (hLD.subset hx))
  have hjuA : Disjoint ((j ∘ u) '' Rim) A := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    exact Set.disjoint_left.mp hja
      ⟨u x,(rzJ x (sphere_subset_closedBall hx)).mpr hx,rfl⟩ hy
  have hjuZ : Disjoint ((j ∘ u) '' D) Z := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    exact Set.disjoint_left.mp hjZ ⟨u x,azI hx,rfl⟩ hy
  have hpu (b : B) : p (b,⟨0,by norm_num⟩) ∈ (j ∘ u) '' ball (0 : P2) 1 := by
    obtain ⟨x,hx,hxp⟩ := hp0 b
    refine ⟨v x,?_,?_⟩
    · have hvD := aBr hx.1
      have cUE : v x ∉ Rim := fun h => hx.2 ((gVv x hx.1).mp h)
      rw [mem_ball_zero_iff]
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hvD)
      exact fun h => cUE (mem_sphere_zero_iff_norm.mpr h)
    · change j (u (v x)) = _
      rw [huv x hx.1]
      exact hxp
  obtain ⟨k,hk,hki,hkR,brK,hkA,hkT⟩ := acpU
    s hR he hSR (j ∘ u) hju (hji.comp hui azI)
    (fun _ hx => hjS (azI hx)) hA hT hZ hjuA hjuZ
    (fun x hx => (hjT (u x) (azI hx)).trans (rzJ x hx)) p hp hpu kZ hcover
  have hkv : e5 e (k ∘ v) d := by
    obtain ⟨L,hL,hLd,hLf⟩ := hv
    rw [←hLd]
    exact hk.afH L hL ⟨L,hL,rfl,hLf⟩
      (fun _ hx => aBr (hLd.subset hx))
  refine ⟨k ∘ v,hkv,?_,fun _ hx => hkR (aBr hx),?_,?_,?_⟩
  · intro x hx y hy hxy
    have fxB := hki (aBr hx) (aBr hy) hxy
    rw [←huv x hx,←huv y hy,fxB]
  · intro x hx
    change k (v x) = j x
    rw [brK ((gVv x (hd.1 hx)).mpr hx)]
    exact congrArg j (huv x (hd.1 hx))
  · apply Set.disjoint_left.mpr
    rintro y ⟨x,hx,rfl⟩ hy
    exact Set.disjoint_left.mp hkA ⟨v x,aBr hx,rfl⟩ hy
  · intro x hx
    exact (hkT (v x) (aBr hx)).trans (gVv x hx)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY
open dO
local notation "Q2" => sphere (0 : Fin 2 → ℝ) 1
theorem aciK
    {E X : Type*} [Qb E] [Qb X]
    (i : C(E, X)) (x : E) (hi : Function.Injective (FundamentalGroup.map i x))
    (alpha : Path x x)
    (ha : orderOf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk alpha)) = 0)
    (n : ℕ) (hn : 0 < n) (gamma : C(Q2, X))
    (kN : ∀ s : unitInterval, gamma (acZ s) =
      i (cW0 alpha n s)) :
    ¬ gamma.Nullhomotopic := by
  intro aag
  have h := Path.Homotopic.gR3 aag acZ
  have hbase : gamma ajf = i x := by
    simpa using kN 0
  have hleft : (acZ.map gamma.continuous).toContinuousMap =
      ((cW0 alpha n).map i.continuous).toContinuousMap :=
    ContinuousMap.ext kN
  have hright : (Path.refl (gamma ajf)).toContinuousMap =
      (Path.refl (i x)).toContinuousMap := ContinuousMap.ext (fun _ => hbase)
  change (acZ.map gamma.continuous).toContinuousMap.HomotopicRel
    (Path.refl (gamma ajf)).toContinuousMap {0, 1} at h
  rw [hleft, hright] at h
  have heq : (FundamentalGroup.map i x)
      ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk alpha)) ^ n) = 1 := by
    rw [rs0]
    exact Path.Homotopic.Quotient.eq.mpr h
  exact (orderOf_eq_zero_iff'.mp ha n hn) (hi (heq.trans (map_one _).symm))
theorem aciL
    {E X : Type*} [Qb E] [Qb X]
    (i : C(E, X)) (x : E) (hi : Function.Injective (FundamentalGroup.map i x))
    (alpha : Path x x)
    (ha : orderOf (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk alpha)) = 0)
    (n : ℕ) (hn : 0 < n) (gamma bzi : C(Q2, X))
    (kN : ∀ s : unitInterval, gamma (acZ s) =
      i (cW0 alpha n s))
    (H : gamma.Homotopic bzi) :
    ¬ bzi.Nullhomotopic := by
  rintro ⟨y, hy⟩
  exact aciK i x hi alpha ha n hn gamma kN
    ⟨y, H.trans hy⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
theorem rt1 (P : uY e R j)
    (he : j3 e R) (hR : Qd R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw))
    {a : ℝ} (ha : 0 < a) (a8q : a ≤ 1 / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (hC : e5 e aFE
      (Q ×ˢ Icc (a / 2) (p - a / 2))) :
    ∃ h : aWM (a / 2) (p - a / 2) ≃ₜ frontier P.vY,
      ∀ z, (h z : X) = P.cju a z := by
  let : T2Space T := a4X.isEmbedding.t2Space
  have o8 : a / 2 < p - a / 2 := by norm_num at a8q ⊢; linarith
  let S : Set E := aWM (a / 2) (p - a / 2)
  let f : E → X := P.cju a
  obtain ⟨K, hK, hKS⟩ := fuG o8
  have hS : Qd S := by
    change IsCompact (aWM (a / 2) (p - a / 2))
    rw [← hKS]
    exact K.adC hK
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hPL := P.nbI he o8 hmark hC
  have hc : Continuous (fun z : S => f z) :=
    continuousOn_iff_continuous_domRestrict.mp hPL.continuousOn
  let H : S ≃ₜ f '' S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn f S (P.acGo ha o8 hmark))
    (hc.subtype_mk _)
  exact ⟨H.trans (Homeomorph.setCongr
    (P.acGp hR hopen ha a8q hmark)), fun _ => rfl⟩
end PoincareMT.aY.uY
end
section
open Set Geometry Metric
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < p) := ⟨by norm_num⟩
theorem aa8.acaC {ι κ : Type*}
    {e : ι → Qa X0 V3} {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    {D S : Set X0} (ball : adW e D S) (theta : ℝ)
    (flg : (a : C0) ≠ (theta : C0)) (gYt : (b : C0) ≠ (theta : C0))
    (zW : ∀ x ∈ S, (Q0 (q5 phi x)).2 = (theta : C0)) :
    ∃ psi : C(H0, H0),
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧
      Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      j3 e (rG psi ⁻¹' AddCircle.nV p a b) ∧
      frontier (rG psi ⁻¹' AddCircle.nV p a b) =
        rG psi ⁻¹' {(a : C0), (b : C0)} ∧
      ∃ (bRl : arQ e a7o (rG psi ⁻¹' {(a : C0)}))
        (bRm : arQ e a7p (rG psi ⁻¹' {(b : C0)})),
        bRl.complexity ≤ lower.complexity ∧ bRm.complexity ≤ upper.complexity ∧
        bRl.count ≤ lower.count ∧ bRm.count ≤ upper.count ∧
        ((rG phi ⁻¹' {(a : C0)} ∩ D).Nonempty → bRl.count < lower.count) ∧
        ((rG phi ⁻¹' {(b : C0)} ∩ D).Nonempty → bRm.count < upper.count) := by
  classical
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  obtain ⟨G, hzero, o9, hone, _, aHl, hPL, hhom, ⟨anW⟩⟩ :=
    jw.acau hd F ball theta zW
  let g : C(X0, X0) := ⟨fun x => G (1, x),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let psi := bda g
  have hq (x : X0) : rG psi x = (Q0 (G (1, x))).2 := by
    change (Q0 (q5 (bda g) x)).2 = _
    rw [bRj]
    rfl
  have hqD (x : X0) (hx : x ∈ D) : rG psi x = (theta : C0) := by
    rw [hq, hone x hx, gdb]
  have hqeq : EqOn (rG psi) (rG phi) Dᶜ := by
    intro x hx
    rw [hq, o9 1 x (fun hi => hx (interior_subset hi))]
    rfl
  have bej := AddCircle.dJZ p ha hab.le hb
  have kO : Disjoint (rG psi ⁻¹' frontier (AddCircle.nV p a b)) D := by
    rw [bej]
    apply Set.disjoint_left.mpr
    intro x hx hxD
    change rG psi x = (a : C0) ∨ rG psi x = (b : C0) at hx
    rw [hqD x hxD] at hx
    exact hx.elim (fun h => flg h.symm) (fun h => gYt h.symm)
  obtain ⟨j9f, rt2⟩ := he.rqV
    (rG phi) (rG psi)
    (AddCircle.br5 p a b).isClosed
    (cW.trans (congrArg (fun Z => rG phi ⁻¹' Z) bej.symm))
    ball.isCompact.isClosed hqeq kO
  rw [bej] at rt2
  have oW (c : C0) (hc : c ≠ (theta : C0)) :
      rG psi ⁻¹' {c} = (rG phi ⁻¹' {c}) \ interior D := by
    have fEe : (rG psi : X0 → C0) = fun x => (Q0 (G (1, x))).2 := funext hq
    rw [fEe]
    exact aHl c hc
  have rt3 (c : C0) (hc : c ≠ (theta : C0)) :
      Disjoint (rG phi ⁻¹' {c}) (frontier D) := by
    rw [ball.frontier_eq]
    apply Set.disjoint_left.mpr
    intro x hx hxS
    exact hc (hx.symm.trans (zW x hxS))
  have hnonempty (c : C0) (hc : c ≠ (theta : C0)) :
      ((rG phi ⁻¹' {c}) \ interior D).Nonempty := by
    rw [← oW c hc]
    obtain ⟨x, hx⟩ := d0o psi anW c
    exact ⟨x, hx⟩
  have jG := lower.nbJ ball.isCompact.isClosed
    (rt3 (a : C0) flg) (hnonempty (a : C0) flg)
  have j4 := upper.nbJ ball.isCompact.isClosed
    (rt3 (b : C0) gYt) (hnonempty (b : C0) gYt)
  rw [← oW (a : C0) flg] at jG
  rw [← oW (b : C0) gYt] at j4
  obtain ⟨bRl, acaD, acaE, acaF⟩ := jG
  obtain ⟨bRm, acaG, acaH, acaI⟩ := j4
  exact ⟨psi, hPL, hhom, ⟨anW⟩, j9f, rt2, bRl, bRm,
    acaD, acaG, acaE, acaH, acaF, acaI⟩
end PoincareMT.aY
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  [Fintype (ayD K P D)]
  (B : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val))
  (h : aDK K P D → E → ℝ)
  (labels : ayD K P D ≃ Fin 2)
  (C : geI K P D hD k9 B h labels)
theorem acFA (i : Fin 4) :
    C.gap i ∩ c6d K P D k9 B h =
      {C.cXd i,C.cXe (i+1)} := by
  apply Subset.antisymm
  · intro z hz
    by_contra he
    exact Set.disjoint_left.mp
      (ngS K P D hD k9 B h labels C i)
      ⟨hz.1,he⟩ hz.2
  · intro z hz
    have rEE {k : Fin 4}
        (hx : z ∈ e5E K P D k9 B h
          (bnN K P D labels k)) :
        z ∈ c6d K P D k9 B h := by
      exact mem_iUnion₂.mpr ⟨(bnN K P D labels k).1,
        (bnN K P D labels k).2,hx⟩
    rcases hz with he | he
    · have hc := (C.nh7 i i z).mpr (Or.inl ⟨rfl,he⟩)
      exact ⟨hc.1,rEE hc.2⟩
    · have hc := (C.nh7 i (i+1) z).mpr (Or.inr ⟨rfl,he⟩)
      exact ⟨hc.1,rEE hc.2⟩
theorem acFB :
    c6c K P D hD k9 B h =
      c6d K P D k9 B h ∪ ⋃ i : Fin 4,C.gap i := by
  apply Subset.antisymm
  · intro z hz
    rcases C.nh4.symm.subset hz with ⟨i,hi⟩ | ⟨i,hi⟩
    · exact Or.inl (mem_iUnion₂.mpr ⟨(bnN K P D labels i).1,
        (bnN K P D labels i).2,hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  · rintro z (hz | hz)
    · obtain ⟨s,j,hz⟩ := mem_iUnion₂.mp hz
      apply C.nh4.subset
      left
      refine ⟨(bnN K P D labels).symm (s,j),?_⟩
      rw [(bnN K P D labels).apply_symm_apply (s,j)]
      exact hz
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact C.geJ i hi
variable (hP : P ≤ K.lJ.pZ)
theorem aLA.rEw
    (T : aLA K P D hD k9 hP labels) (i : Fin 4) :
    ({aBN (T.bzx i)
        (bRt K P D k9 T.bands labels (T.ape.order i)),
      aBN (T.bzx i)
        (bRt K P D k9 T.bands labels (T.ape.order (i+1)))} : Set _) =
      {T.gaps.cXd (T.matching.symm i),
        T.gaps.cXe (T.matching.symm i+1)} := by
  have hsub : T.ape.rim i ⊆ T.ape.ab0 i :=
    subset_union_left.trans (T.ape.ab0_ball i).1
  have r7 := (T.ape.d0P i).aqT
    (ktR (T.nhX i)) hsub
    (geR (T.bzx i)).injOn
  simp only [image_pair] at r7
  rw [T.e5B i] at r7
  exact r7.fus
    (T.gaps.fyS (T.matching.symm i))
theorem aLA.rEv
    (T : aLA K P D hD k9 hP labels) (i : Fin 4) :
    c6d K P D k9 T.bands T.bjW ∩
        aBN (T.bzx i) '' T.ape.rim i =
      {aBN (T.bzx i)
        (bRt K P D k9 T.bands labels (T.ape.order i)),
      aBN (T.bzx i)
        (bRt K P D k9 T.bands labels (T.ape.order (i+1)))} := by
  rw [T.e5B i,inter_comm,
    acFA K P D hD k9 T.bands T.bjW labels T.gaps]
  exact (T.rEw K P D hD k9 labels hP i).symm
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P)
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  (hP : P ≤ K.lJ.pZ)
  [Fintype (ayD K P D)]
  (labels : ayD K P D ≃ Fin 2)
variable {K P D hD k9 hP labels}
namespace aLA
variable (A : aLA K P D hD k9 hP labels)
noncomputable def a6c (i : Fin 4) (x : E) :
    (E × (aDK K P D → ℝ)) × (Fin 4 → ℝ) :=
  cjA A.bzx A.cjB i x
theorem nh9 :
    Pairwise (fun i j ↦ Disjoint (aBN (A.bzx i) '' A.ape.rim i)
      (aBN (A.bzx j) '' A.ape.rim j)) := by
  intro i j hij
  rw [A.e5B, A.e5B]
  exact A.gaps.ngU (fun h ↦ hij (A.matching.symm.injective h))
variable (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
include hbound
theorem nid :
    Prod.fst '' bNO K P D hD k9 A.bands A.bjW ∩
        K.aaB.aH1 (aT4 K P hP) ⊆
      K.aaB.bez (aT4 K P hP) := by
  rw [ktn K P D hD k9 hP hbound]
  exact fun _ hx ↦ ⟨hx.2, hx.1⟩
theorem nie :
    bNO K P D hD k9 A.bands A.bjW ∩
        Prod.fst ⁻¹' K.aaB.bez (aT4 K P hP) =
      ⋃ i, aBN (A.bzx i) '' A.ape.rim i := by
  rw [acFd K P D hD k9 A.bands A.bjW
    hP hbound labels A.gaps (fun i x hx ↦ (A.i3k i x hx).2)]
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    refine mem_iUnion.mpr ⟨A.matching i, ?_⟩
    rw [A.e5B, A.matching.symm_apply_apply]
    exact hi
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rw [A.e5B] at hi
    exact mem_iUnion.mpr ⟨A.matching.symm i, hi⟩
theorem nhk :
    A.carrier ∩ A.af8 ⁻¹' {A.ape.center} =
      range (fun i : Fin 4 ↦ A.a6c i A.ape.center) := by
  exact A.ape.acDF A.bzx A.cjB _
    (fun i x hx ↦ (A.e5C i x hx).2)
    (A.nid hbound)
    (A.nie hbound)
theorem nhm (i : Fin 4) {x : E}
    (hx : x ∈ A.ape.aHE i) (hxc : x ≠ A.ape.center) :
    A.carrier ∩ A.af8 ⁻¹' {x} =
      {A.a6c i x, A.a6c (i + 3) x} := by
  exact A.ape.acDG A.bzx A.cjB _
    (fun i x hx ↦ (A.e5C i x hx).2)
    (A.nid hbound)
    (A.nie hbound) i hx hxc
theorem acFC {x : E}
    (hx : x ∈ K.aaB.aH1 (aT4 K P hP))
    (hsp : x ∉ ⋃ i, A.ape.aHE i) :
    ∃ i : Fin 4, A.carrier ∩ A.af8 ⁻¹' {x} = {A.a6c i x} := by
  exact A.ape.acDI A.bzx A.cjB _
    (fun i x hx ↦ (A.e5C i x hx).2)
    (A.nid hbound)
    (A.nie hbound) hx hsp
omit hbound in
theorem nhb {x : E}
    (hx : x ∉ K.aaB.aH1 (aT4 K P hP)) :
    A.carrier ∩ A.af8 ⁻¹' {x} =
      aWP '' (bNO K P D hD k9 A.bands A.bjW ∩
        Prod.fst ⁻¹' {x}) := by
  exact A.ape.acDD A.bzx A.cjB _ hx
theorem nho (s : ayD K P D) {x : E}
    (hx : x ∈ buD K (aGU K P k9 s.val)
      ((A.bands s).ends 0) ((A.bands s).ends 1))
    (hxP : x ∉ K.aaB.aH1 (aT4 K P hP)) :
    A.carrier ∩ A.af8 ⁻¹' {x} =
      {aWP (a1b A.bjW (s, 0) x),
        aWP (a1b A.bjW (s, 1) x)} := by
  rw [A.nhb hxP,
    rC9 K P D hD k9 A.bands A.bjW hbound s hx,
    image_pair]
theorem nhq {x : E} (hxK : x ∈ K.space)
    (hsp : x ∉ ⋃ i, A.ape.aHE i)
    (bix : x ∉ geK K P D k9 A.bands) :
    ∃ p, A.carrier ∩ A.af8 ⁻¹' {x} = {p} := by
  by_cases hxP : x ∈ K.aaB.aH1 (aT4 K P hP)
  · obtain ⟨i, hi⟩ := A.acFC hbound hxP hsp
    exact ⟨A.a6c i x, hi⟩
  · have hcover :
        K.aaB.aH1 (aT4 K P hP) ∪
          K.aaB.aH1 (aT4 K P hP)ᶜ = K.space := by
      rw [← K.aaB.gUa, union_compl_self,
        K.aaB.mRx]
      exact K.azA.aaN
    have iXF : x ∈ Prod.fst ''
        bNO K P D hD k9 A.bands A.bjW := by
      rw [ktn K P D hD k9 hP hbound]
      exact (hcover.symm.subset hxK).resolve_left hxP
    obtain ⟨p, hp⟩ := rC6 K P D hD k9
      A.bands A.bjW hbound (fun i x hx ↦ (A.i3k i x hx).2)
      iXF bix
    refine ⟨aWP p, ?_⟩
    rw [A.nhb hxP, hp, image_singleton]
omit hbound in
theorem ktm (i : Fin 4) :
    A.a6c i '' (A.ape.aHE i ∪ A.ape.aHE (i + 1)) ⊆ A.rim := by
  exact A.ape.rDF A.bzx A.cjB
    (fun i x hx ↦ (A.e5C i x hx).2) A.nh9 _ i
omit hbound in
theorem acCR (i : Fin 4) : A.a6c i A.ape.center ∈ A.rim :=
  A.ktm i
    (mem_image_of_mem _ (Or.inl (A.ape.nhE i)))
end aLA
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
theorem acCX
    (hconn : IsConnected K.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (hzero : K.aiu = 0) :
    ∃ (P : SimpleGraph K.vertices) (hP : P ≤ K.lJ.pZ)
      (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
        K.lJ.toPreAbstractSimplicialComplex))
      (hD : D ≤ ayq K.lJ.toPreAbstractSimplicialComplex P),
      P.IsTree ∧ D.IsTree ∧
      let _ : Fintype (ayD K P D) := Fintype.ofFinite _
      ∃ labels : ayD K P D ≃ Fin 2,
        Nonempty (aLA K P D hD k9 hP labels) := by
  have hK : K.faces.Finite := Set.toFinite _
  have r7 := K.bns hK hconn
  have htri := K.eCE
    (K.eCF hK hpure hconn abz)
  obtain ⟨P, hP, duN, D, hD, dhB, L, hL, _, hcount⟩ :=
    K.lJ.rdH r7
      (dKu K k9) htri
  have aIs : L.card = 2 := by
    have aeu := K.dut
    rw [hzero] at aeu
    have acDk := congrArg (fun n : ℕ ↦ (n : ℤ)) hcount
    simp only [Nat.cast_add, Nat.cast_ofNat] at acDk
    omega
  refine ⟨P, hP, D, hD, duN, dhB, ?_⟩
  let _ : Fintype (ayD K P D) := Fintype.ofFinite _
  let f : ayD K P D → L := fun s ↦
    ⟨aGU K P k9 s.val,
      (hL _).mpr ⟨s.val, rfl, s.property⟩⟩
  have hfi : Function.Injective f := by
    intro s t heq
    have hv : aGU K P k9 s.val =
        aGU K P k9 t.val := congrArg (fun z : L ↦ z.val) heq
    exact rDh K P D k9 hv
  have hfs : Function.Surjective f := by
    rintro ⟨e, he⟩
    obtain ⟨s, hse, hs⟩ := (hL e).mp he
    exact ⟨⟨s, hs⟩, Subtype.ext hse⟩
  let labels : ayD K P D ≃ Fin 2 :=
    (Equiv.ofBijective f ⟨hfi, hfs⟩).trans
      (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using aIs))
  exact ⟨labels, acDl K P D hD k9 hP labels
    hpure abz duN dhB⟩
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => unitInterval
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acgi
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma) (r : ℝ → P2)
    (hr : fF r (Icc 0 1))
    (hr0 : r 0 = (0, -1)) (hr1 : r 1 = (0, 1))
    (r8 : ∀ t : I, aen 8 (by norm_num)
      (((r t).1 : Circle), (r t).2) = gamma t)
    (ju : ∀ t : I, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 32)
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)}.Finite)
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x)) :
    eEH gamma := by
  classical
  generalize hn : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ,
    (r x).1 = c + 32 * (k : ℝ)}.ncard = n
  induction n using Nat.strong_induction_on generalizing gamma r with
  | h n ih =>
    by_cases kS : ∃ x ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)
    · obtain ⟨G, r', hG, hr', hi', hr0', hr1', c3Y, a3J, dlr,
        oFl, cyb, hcount, a2v⟩ :=
        aceC gamma hinj r hr hr0 hr1
          (fun t ht => ju ⟨t, ht⟩) kZ r8 hc hfinite hreg kS
      have clG : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ,
          (r' x).1 = c + 32 * (k : ℝ)}.ncard < n := by omega
      have aQu : eEH
          ⟨fun t => G (gamma t), G.continuous.comp gamma.continuous⟩ :=
        ih _ clG _ (G.injective.comp hinj) r' hr' hr0' hr1' dlr
          (fun t => c3Y t t.property) a3J cyb a2v rfl
      exact aQu.acfn gamma G hG
    · exact acfW gamma hr
        (rvo gamma hinj r8) hr0 hr1 r8 ju kZ hc.1 hc.2
        (fun t ht k heq => kS ⟨t, ht, k, heq⟩)
theorem acem
    (gamma : C(I, Ann)) (hinj : Function.Injective gamma) (r : ℝ → P2)
    (hr : fF r (Icc 0 1))
    (hr0 : r 0 = (0, -1)) (hr1 : r 1 = (0, 1))
    (r8 : ∀ t : I, aen 8 (by norm_num)
      (((r t).1 : Circle), (r t).2) = gamma t)
    (ju : ∀ t : I, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1) :
    eEH gamma := by
  obtain ⟨c, hc, hfinite, hreg⟩ := acgj
    (hr.postcomp (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)
  exact acgi gamma hinj r hr hr0 hr1
    r8 ju kZ hc hfinite hreg
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acek
    {X V ι : Type*} [Qb X]
    [Qc V] [Qe ℝ V] [FiniteDimensional ℝ V]
    (e : ι → Qa X V)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V)
    {B : Set X} (A : Ann ≃ₜ B)
    (j : P2 → X) (hj : e5 e j Ann)
    (aOM : ∀ x : Ann, j x = (A x : X))
    (gamma : C(Q2, B)) (hinj : Function.Injective gamma)
    (g : V2 → X) (hg : e5 e g Q2)
    (ag6 : ∀ x : Q2, g x = (gamma x : X))
    (ahb : ∀ x : Q2, -1 < depth 8 (A.symm (gamma x) : P2) ∧
      depth 8 (A.symm (gamma x) : P2) < 1)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1) :
    ∃ G : Ann ≃ₜ Ann, G.f8 ∧ G.symm.f8 ∧
      (∀ x : Ann, depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1 → G x = x) ∧
      G '' range (fun x => A.symm (gamma x)) = range aU1 ∧
      ∃ q : Q2 ≃ₜ Circle, ∀ x : Q2,
        G (A.symm (gamma x)) = aU1 (q x) := by
  let K := aK2.aSn a7i
  have hK : K.faces.Finite :=
    aK2.bew a7i
  have hKs : K.space = Q2 :=
    (aK2.a69 a7i).trans
      bD9
  let T : K.space ≃ₜ Q2 := Homeomorph.setCongr hKs
  let bFb : C(K.space, B) := gamma.comp ⟨T, T.continuous⟩
  obtain ⟨f, hf, hfv⟩ := ncg e lV A j hj aOM
    K hK bFb g (hKs.symm ▸ hg) (fun x => ag6 (T x))
  let delta : C(Q2, Ann) :=
    ⟨fun x => A.symm (gamma x), A.symm.continuous.comp gamma.continuous⟩
  have hvalue (x : Q2) : f x = (delta x : P2) := hfv (T.symm x)
  have hdelta : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map delta.continuous)) ≠ 1 := by
    have hi := FundamentalGroup.dJ2
      (⟨A.symm, A.symm.continuous⟩ : C(B, Ann)) ⟨A, A.continuous⟩
      A.apply_symm_apply (gamma ajf)
    intro hn
    apply anv
    apply hi
    rw [map_one]
    exact hn
  obtain ⟨G, hG, hGi, duu, hrange, q, hq⟩ :=
    mJc delta (A.symm.injective.comp hinj)
      f (hKs ▸ hf) hvalue ahb hdelta
  refine ⟨G, hG, hGi, ?_, hrange, q, hq⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨z, rfl⟩ := (beC false).symm.subset hx
    exact duu false z
  · obtain ⟨z, rfl⟩ := (beC true).symm.subset hx
    exact duu true z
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
theorem accZ
    {Y : Type*} [Qb Y] (gamma : C(Q2, Y))
    (kN : ¬ gamma.Nullhomotopic) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1 := by
  intro hn
  exact kN (dYg gamma (Path.Homotopic.Quotient.eq.mp hn))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L]
  {E α β γ : Type*} [Qc E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
local notation "V" => ((ι ⊕ κ) → ℝ)
local notation "J" => Finset.univ.map (Function.Embedding.inl : ι ↪ ι ⊕ κ)
local notation "D" => ap1 J
local notation "R" => p7 ι κ L
local notation "X" => lY ι κ L
theorem rk0
    (e : α → Qa X (Fin 3 → ℝ))
    (e' : γ → Qa X (Fin 3 → ℝ))
    (d : β → Qa X (Fin 3 → ℝ))
    (hd : aex ι κ L d)
    (N : Set X)
    (aro : aIT e e' (ContinuousMap.id R)
      ((Subtype.val : R → X) ⁻¹' N))
    (g : abh ι κ L ≃ₜ abh ι κ L)
    (hg : bbz e' d (bjS ι κ L g))
    (G : D ≃ₜ D)
    (hG : ∀ y, ((bgs ι κ (G y)).1,
        QuotientAddGroup.mk (bgs ι κ (G y)).2) =
      g ((bgs ι κ y).1,
        QuotientAddGroup.mk (bgs ι κ y).2))
    (p : Qa V V) (hps : p.source = univ)
    (hp : k7 p p.source)
    (A : V ≃ₜ V) (hA : ∀ y : D, A (p y) = p (G y))
    (P : Set V) (hPD : P ⊆ D) (ba3 : EqOn p id P)
    (hPN : ∀ y ∈ P, aU8 ι κ L y ∈ N)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (u : K.space ≃ₜ P) (f : E → X)
    (hf : e5 e f K.space)
    (hfu : ∀ x : K.space, f x = aU8 ι κ L (u x)) :
    (u.trans (A.image P)).f8 := by
  classical
  let uD : K.space → D := fun x => ⟨u x, hPD (u x).property⟩
  let z : D := ⟨0, by intro j _; simp⟩
  let param : E → D := fun x => if hx : x ∈ K.space then uD ⟨x, hx⟩ else z
  have gXy (x : K.space) : (param x : V) = (u x : V) := by
    simp only [param, dif_pos x.property, uD]
  have u7 : ContinuousOn param K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.space.domRestrict param = uD := by
      funext x
      change param x = uD x
      simp only [param, dif_pos x.property]
    rw [heq]
    exact (continuous_subtype_val.comp u.continuous).subtype_mk _
  have mkX : e5 e
      (fun x => (dhL ι κ L (param x) : X)) K.space := by
    apply hf.congr
    intro x hx
    change f x = aU8 ι κ L (param x)
    rw [gXy ⟨x, hx⟩]
    exact hfu ⟨x, hx⟩
  have m7o : MapsTo (fun x => dhL ι κ L (param x))
      K.space ((Subtype.val : R → X) ⁻¹' N) := by
    intro x hx
    change aU8 ι κ L (param x) ∈ N
    rw [gXy ⟨x, hx⟩]
    exact hPN (u ⟨x, hx⟩) (u ⟨x, hx⟩).property
  have hPL := abSG e e' d hd
    ((Subtype.val : R → X) ⁻¹' N) aro g hg G hG p hps hp
    K hK param u7 mkX m7o
  exact abMy u param gXy p ba3 G A hA hPL
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.a57
local notation "V" => (Fin 3 → ℝ)
local notation "D" => ap1 ({0, 1} : Finset (Fin 3))
private theorem abJa :
    D ∩ closedBall (0 : V) 2 ⊆ Icc lowerBound upperBound := by
  intro x hx
  have hzero : |x 0| ≤ 1 := hx.1 0 (by simp)
  have hone : |x 1| ≤ 1 := hx.1 1 (by simp)
  have htwo : |x 2| ≤ 2 := by
    simpa only [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
        (mem_closedBall_zero_iff.mp hx.2) 2
  constructor
  · intro i
    fin_cases i
    · exact (abs_le.mp hzero).1
    · exact (abs_le.mp hone).1
    · exact (abs_le.mp htwo).1
  · intro i
    fin_cases i
    · exact (abs_le.mp hzero).2
    · exact (abs_le.mp hone).2
    · exact (abs_le.mp htwo).2
theorem rjB (A : V ≃ₜ V)
    (bJS : ∀ x : V, 2 ≤ ‖x‖ → A x = x)
    (bKI : EqOn A id (Dᶜ ∪ frontier D)) :
    EqOn A id (interior (Icc lowerBound upperBound))ᶜ := by
  intro x hx
  by_cases hn : 2 ≤ ‖x‖
  · exact bJS x hn
  by_cases hxi : x ∈ interior D
  · have hball : x ∈ ball (0 : V) 2 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
    have hint : x ∈ interior (D ∩ closedBall (0 : V) 2) := by
      rw [interior_inter]
      exact ⟨hxi, ball_subset_interior_closedBall hball⟩
    exact (hx (interior_mono abJa hint)).elim
  by_cases hxd : x ∈ D
  · exact bKI (Or.inr ⟨subset_closure hxd, hxi⟩)
  · exact bKI (Or.inl hxd)
theorem abJb
    (P : Set V) (delta : Bool → Set V)
    (hPL : P ⊆ Icc lowerBound upperBound)
    (bpA : P ∩ frontier (Icc lowerBound upperBound) = side)
    (hdP : ∀ j, delta j ⊆ P) (eey : ∀ j, delta j ∩ side = rim j)
    (hdisjoint : Disjoint (delta false) (delta true))
    (A : V ≃ₜ V) (bJS : ∀ x : V, 2 ≤ ‖x‖ → A x = x)
    (bKI : EqOn A id (Dᶜ ∪ frontier D))
    (hball : c8 ((ℝ × ℝ) × ℝ) (A '' P)
      ((side ∪ A '' delta false) ∪ A '' delta true))
    (aj9 : ∀ j, c8 (ℝ × ℝ) (A '' delta j) (rim j))
    (e : ∀ j, source.disk j ≃ₜ A '' delta j) (he : ∀ j, (e j).f8)
    (hfix : ∀ j (x : source.disk j), (x : V) ∈ rim j → (e j x : V) = x) :
    ∃ Q : V ≃ₜ V,
      fF (Q : V → V) (closedBall (0 : V) 1) ∧
      (∀ x : V, 2 ≤ ‖x‖ → Q x = x) ∧
      EqOn Q id (Dᶜ ∪ frontier D) ∧
      MapsTo Q (closedBall (0 : V) 1) (A '' P) := by
  obtain ⟨T, hTP, hTd⟩ := abJc frame source
    P delta hPL bpA hdP eey hdisjoint A (rjB A bJS bKI)
    hball aj9
  let e' : ∀ j, source.disk j ≃ₜ T.disk j :=
    fun j => (e j).trans (Homeomorph.setCongr (hTd j).symm)
  have he' (j : Bool) : (e' j).f8 := by
    obtain ⟨f, hf, heval⟩ := he j
    exact ⟨f, hf, heval⟩
  have cYt (j : Bool) (x : source.disk j)
      (hx : (x : V) ∈ frame.rim j) : (e' j x : V) = x := hfix j x hx
  obtain ⟨Q, hQ, cMV, ei7, _, bBh⟩ := abJd T e' he' cYt
  exact ⟨Q, hQ, cMV, ei7, fun x hx => hTP ▸ bBh hx⟩
end PoincareMT.aY.a57
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "Y" => ((Set.singleton c4n)ᶜ : Set W)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "R" => p7 (Fin 0) (Fin 3) afV
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 0 ↪ Fin 0 ⊕ Fin 3)
local notation "D" => ap1 J
local notation "pi" => aU8 (Fin 0) (Fin 3) afV
instance afAc : T2Space W := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  exact e4r.isEmbedding.t2Space
theorem abIw
    (h : Qa ayp.Ambient V3) (hsource : h.source = univ)
    (wall : ∀ e : Y → Qa Y V3, b2X e)
    (brown : dhy)
    (prime : ∀ charts : Set (Qa W V3),
      ccO (Fin 0) (Fin 3) afV
        (fun c : charts => (c : Qa W V3)))
    (approximation : ∀ (charts : Set (Qa W V3))
      (d : ((Fin 0 → ℝ) × V3) → Qa W V3),
      dhz
        (fun c : charts => (c : Qa W V3)) d R)
    (rigidity : ∀ (charts : Set (Qa W V3))
      (d : ((Fin 0 → ℝ) × V3) → Qa W V3),
      cMU (Fin 0) (Fin 3) afV
        (fun c : charts => (c : Qa W V3)) d) :
    ∃ B : V ≃ₜ V,
      fF
        ((fun x : V => h (ayp.vector (fun j => x (Sum.inr j)))) ∘ B)
        (closedBall (0 : V) 1) ∧
      Nonempty (ContinuousMap.HomotopyWith (ContinuousMap.id V) ⟨B, B.continuous⟩
        (fun f => IsHomeomorph f ∧ (∀ x, 2 ≤ ‖x‖ → f x = x) ∧
          ∀ x ∈ Dᶜ ∪ frontier D, f x = x)) := by
  classical
  obtain ⟨d, charts, hd, he, r, c, hr, dsP, ana⟩ :=
    abIx h hsource wall brown
  let e : charts → Qa W V3 := fun i => i
  let origin : W := (0, QuotientAddGroup.mk (0 : V3))
  have horigin : origin ∈ (e c).source :=
    (ana 0 (by simpa only [norm_zero] using hr.le)).1
  obtain ⟨P0, abIy, abIz⟩ :=
    abIA e c origin horigin
  have hR : R = univ := by
    ext y
    have hy : y.1 = 0 := Subsingleton.elim _ _
    simp [p7, hy]
  have hempty : aIT e d (ContinuousMap.id R) ∅ := {
    bh2 := he
    ciT := hd.domain
    acq := isOpen_empty
    coordinates := by intro x hx; exact False.elim hx }
  obtain ⟨replacement, N, hN, hP0N, _, _, wL, g, abw,
    G, hG, _, _, _, _, p, hps, _, bX1, _, _, dJQ, A, hA, ⟨HA⟩⟩ :=
    m4H (Fin 0) (Fin 3)
      afV e d (by simp) (by simp) he hd (prime charts)
      (fun replacement => approximation replacement d)
      (fun replacement => rigidity replacement d) P0 abIz ∅
      (by simp [hR]) hempty (r := 3 / 2) (by norm_num) (by norm_num)
  let e' : replacement → Qa W V3 := fun i => i
  have hpi : Continuous pi :=
    (continuous_pi fun i => continuous_apply (Sum.inl i)).prodMk
      (QuotientAddGroup.continuous_mk.comp
        (continuous_pi fun i => continuous_apply (Sum.inr i)))
  have gyW : pi (0 : V) = origin := rfl
  let P : Set V := ball 0 r ∩ pi ⁻¹' N
  have hopen : IsOpen P := isOpen_ball.inter (hN.preimage hpi)
  have a35 : (0 : V) ∈ interior P := by
    rw [hopen.interior_eq]
    refine ⟨mem_ball_self hr, ?_⟩
    change pi (0 : V) ∈ N
    rw [gyW]
    exact hP0N (Or.inl abIy)
  have hPC : P ⊆ closedBall (0 : V) 1 := by
    intro x hx
    have hxnorm : ‖x‖ < r := mem_ball_zero_iff.mp hx.1
    exact mem_closedBall_zero_iff.mpr (by linarith)
  have hfree (x : V) : ‖fun j : Fin 3 => x (Sum.inr j)‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    exact fun j => norm_le_pi_norm x (Sum.inr j)
  have rjj (x : V) : pi x =
      (0, QuotientAddGroup.mk (fun j : Fin 3 => x (Sum.inr j))) := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  let original : V → V3 := fun x => h (ayp.vector (fun j => x (Sum.inr j)))
  have lC (x : V) (hx : x ∈ P) : pi x ∈ (e c).source := by
    rw [rjj]
    exact (ana _ ((hfree x).trans (mem_ball_zero_iff.mp hx.1).le)).1
  have oA (x : V) (hx : x ∈ P) :
      original x = (ContinuousAffineMap.id ℝ V3) (e c (pi x)) := by
    change h (ayp.vector (fun j => x (Sum.inr j))) = e c (pi x)
    rw [rjj]
    exact (ana _ ((hfree x).trans (mem_ball_zero_iff.mp hx.1).le)).2.symm
  have bJS (x : V) (hx : 2 ≤ ‖x‖) : A x = x := by
    have hfix := (HA.prop 1).2.1 x hx
    change HA (1, x) = x at hfix
    rwa [HA.apply_one] at hfix
  have bKI (x : V) (hx : x ∈ Dᶜ ∪ frontier D) : A x = x := by
    have hfix := (HA.prop 1).2.2 x hx
    change HA (1, x) = x at hfix
    rwa [HA.apply_one] at hfix
  obtain ⟨data, z4⟩ := abIC
    original e d hd p hps bX1 dJQ A G hA bJS P hPC a35 c
      (ContinuousAffineMap.id ℝ V3) lC oA
  obtain ⟨B, _, hB, hBH⟩ := m4I
    original e e' d ((Subtype.val : R → W) ⁻¹' N) wL g abw G hG
      p hps A hA bJS bKI data (by
        intro x hx
        rw [z4] at hx
        exact hx.2)
  exact ⟨B, hB, hBH⟩
end PoincareMT.aY
end
