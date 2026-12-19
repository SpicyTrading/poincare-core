/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.Maps.OpenQuotient
import PoincareCore.Part104
import PoincareCore.Part103
import PoincareCore.Part102
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => EuclideanSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => IsCompact
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => ContractibleSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Geometry ContinuousLinearMap
namespace PoincareMT.aY.Smoothing
section Singleton
variable {E F : Type*} [Qd E] [Qg ℝ E]
  [Qd F] [Qg ℝ F] [Subsingleton F]
theorem abTn (J : F →L[ℝ] E) :
    Qh (cjp J ({0} : Set E)) := by
  have : Nonempty (cjp J ({0} : Set E)) := by
    refine ⟨⟨0, (fun _ => Subsingleton.elim _ _), ?_⟩⟩
    intro x hx y hy _
    exact (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
  infer_instance
end Singleton
variable {E : Type*} [Qd E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
theorem abTo (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) {u v : E} (huv : u ≠ v)
    (ace : (K.aaQ s).faces = {({u} : Finset E), {v}}) :
    Qh (c5T
      (1 + Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction) (K.ags s).space) := by
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : p ∈ affineSpan ℝ (s : Set E) := mem_affineSpan ℝ hps
  let L := (affineSpan ℝ (s : Set E)).direction
  let f := L.cWN p
  have hf : ∀ x ∈ s, f x = 0 := fun x hx =>
    L.m7r p
      ((affineSpan ℝ (s : Set E)).vsub_mem_direction (mem_affineSpan ℝ hx) hp)
  have hu : u ∈ (K.aaQ s).vertices := by
    change {u} ∈ (K.aaQ s).faces
    rw [ace]
    exact Or.inl rfl
  have hv : v ∈ (K.aaQ s).vertices := by
    change {v} ∈ (K.aaQ s).faces
    rw [ace]
    exact Or.inr rfl
  let labels : Fin 2 → (K.aaQ s).vertices := ![⟨u, hu⟩, ⟨v, hv⟩]
  have ae0 : Function.Injective labels := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (huv (congrArg Subtype.val hij)).elim
    · exact (huv (congrArg Subtype.val hij).symm).elim
    · rfl
  have hpair : LinearIndependent ℝ ![f u, f v] := by
    convert (K.iZq hK hs hp).comp labels ae0 using 1
    funext i
    fin_cases i <;> rfl
  let J : ℝ →L[ℝ] ↥(Lᗮ) := toSpanSingleton ℝ (f u)
  have hJ : Function.Injective J := smul_left_injective ℝ (hpair.ne_zero 0)
  have hnormal : f '' (K.ags s).space = gXA (f u) (f v) :=
    K.abTp hs f hf ace
  let : Qh (cjp J (f '' (K.ags s).space)) := by
    rw [hnormal]
    exact abTh (f u) (f v) hpair
  have ht : s ∪ {u} ∈ (K.ags s).faces :=
    ⟨hu.2.2, by simpa only [← Finset.union_assoc, Finset.union_self] using hu.2.2⟩
  have hframe : (L.cWO J).range ≤
      (affineSpan ℝ ((s ∪ {u} : Finset E) : Set E)).direction := by
    apply AffineSubspace.abTq _ _
      (affineSpan_mono ℝ (show (s : Set E) ⊆ ((s ∪ {u} : Finset E) : Set E) from
        Finset.subset_union_left)) hp
    exact mem_affineSpan ℝ (Finset.mem_union_right s (Finset.mem_singleton_self u))
  have h := K.m7s hK hs hp J hJ ht hframe
  rwa [CommSemiring.finrank_self] at h
theorem abTr (K : SimplicialComplex ℝ E)
    (hK : AffineIndependent ℝ ((↑) : K.vertices → E))
    {s : Finset E} (hs : s ∈ K.faces) (ace : (K.aaQ s).faces = ∅) :
    Qh (c5T
      (Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction) (K.ags s).space) := by
  obtain ⟨p, hps⟩ := K.nonempty_of_mem_faces hs
  have hp : p ∈ affineSpan ℝ (s : Set E) := mem_affineSpan ℝ hps
  let L := (affineSpan ℝ (s : Set E)).direction
  let f := L.cWN p
  have hf : ∀ x ∈ s, f x = 0 := fun x hx =>
    L.m7r p
      ((affineSpan ℝ (s : Set E)).vsub_mem_direction (mem_affineSpan ℝ hx) hp)
  let J : (Fin 0 → ℝ) →L[ℝ] ↥(Lᗮ) := 0
  have hJ : Function.Injective J := fun _ _ _ => Subsingleton.elim _ _
  have hnormal : f '' (K.ags s).space = {0} :=
    K.abTs hs f hf ace
  let : Qh (cjp J (f '' (K.ags s).space)) := by
    rw [hnormal]
    exact abTn J
  have ht : s ∈ (K.ags s).faces := ⟨hs, by simpa only [Finset.union_self] using hs⟩
  have hframe : (L.cWO J).range ≤ (affineSpan ℝ (s : Set E)).direction :=
    L.m7t L J le_rfl (fun _ => L.zero_mem)
  have h := K.m7s hK hs hp J hJ ht hframe
  rwa [Module.finrank_zero_of_subsingleton, zero_add] at h
end PoincareMT.aY.Smoothing
end
section
open Set
namespace PoincareMT.aY
variable {E : Type*} [Qd E] [Qg ℝ E]
private theorem abSO [Nontrivial E]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : IsConnected (frontier U)) (hVf : IsConnected (frontier V))
    (hdis : Disjoint (frontier U) (frontier V)) :
    Disjoint (closure U) (closure V) ∨
      closure U ⊆ closure V ∨ closure V ⊆ closure U := by
  have mEu := hUf.isPreconnected.e0n hV hdis.symm
  have fLF := hVf.isPreconnected.e0n hU hdis
  have kO {P Q : Set E} (h : frontier Q ⊆ (closure P)ᶜ) :
      Disjoint (frontier Q) P := by
    exact Set.disjoint_left.mpr fun x hxQ hxP => h hxQ (subset_closure hxP)
  rcases mEu with f52 | dHR
  · rcases fLF with f53 | cGu
    · have cW : frontier (U ∪ V) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hnot : x ∉ U ∪ V := by
          simpa only [(hU.union hV).interior_eq] using hx.2
        have hcl : x ∈ closure U ∪ closure V := by
          rw [← closure_union]
          exact hx.1
        rcases hcl with hxU | hxV
        · exact hnot (Or.inr (f52 ⟨hxU,
            fun hi => hnot (Or.inl (interior_subset hi))⟩))
        · exact hnot (Or.inl (f53 ⟨hxV,
            fun hi => hnot (Or.inr (interior_subset hi))⟩))
      have hall := (isClopen_iff_frontier_eq_empty.mpr cW).eq_univ
        (hUc.nonempty.mono subset_union_left)
      exact (NormedSpace.unbounded_univ ℝ E (hall ▸ hUb.union hVb)).elim
    · right
      left
      apply closure_mono
      apply hUc.isPreconnected.aTT hV (kO cGu)
      obtain ⟨x, hx⟩ := hUf.nonempty
      exact (closure_inter_open_nonempty_iff hV).mp
        ⟨x, frontier_subset_closure hx, f52 hx⟩
  · rcases fLF with f53 | cGu
    · right
      right
      apply closure_mono
      apply hVc.isPreconnected.aTT hU (kO dHR)
      obtain ⟨x, hx⟩ := hVf.nonempty
      exact (closure_inter_open_nonempty_iff hU).mp
        ⟨x, frontier_subset_closure hx, f53 hx⟩
    · left
      have hopen : Disjoint U V := by
        apply Set.disjoint_left.mpr
        intro x hxU hxV
        have hsub := hUc.isPreconnected.aTT hV
          (kO cGu) ⟨x, hxU, hxV⟩
        obtain ⟨y, hy⟩ := hUf.nonempty
        exact dHR hy (closure_mono hsub (frontier_subset_closure hy))
      apply Set.disjoint_iff_inter_eq_empty.mpr
      rw [Set.kcD hU hV hopen]
      exact Set.disjoint_iff_inter_eq_empty.mp hdis
private theorem rmX [FiniteDimensional ℝ E]
    {B : Set E} (hB : Qe B) (hne : B.Nonempty) {v : E} (hv : v ≠ 0) :
    ¬ (fun x => v + x) '' B ⊆ B := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn hne
    f.continuous_of_finiteDimensional.continuousOn
  intro hsub
  have hle := hmax (hsub ⟨x, hx, rfl⟩)
  change f (v + x) ≤ f x at hle
  rw [map_add, hf] at hle
  linarith
private theorem abSP [FiniteDimensional ℝ E]
    {B : Set E} (hB : Qe B) (hne : B.Nonempty) {v : E} (hv : v ≠ 0) :
    ¬ B ⊆ (fun x => v + x) '' B := by
  intro hsub
  apply rmX hB hne (neg_ne_zero.mpr hv)
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzx⟩ := hsub hx
  rw [← hzx]
  simpa only [← add_assoc, neg_add_cancel, zero_add] using hz
theorem abSQ [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : IsConnected U) (hUf : IsConnected (frontier U))
    {v : E} (hv : v ≠ 0)
    (hdis : Disjoint (frontier U) ((fun x => v + x) '' frontier U)) :
    Disjoint (closure U) ((fun x => v + x) '' closure U) := by
  let : Nontrivial E := ⟨⟨v, 0, hv⟩⟩
  let t : E ≃ₜ E := (ContinuousAffineEquiv.constVAdd ℝ E v).toHomeomorph
  let V : Set E := t '' U
  have hV : IsOpen V := t.isOpen_image.mpr hU
  have hB : Qe (closure U) := hUb.isCompact_closure
  have hVb : Bornology.IsBounded V :=
    (hB.image t.continuous).isBounded.subset (image_mono subset_closure)
  have hVc : IsConnected V := hUc.image t t.continuous.continuousOn
  have hVf : IsConnected (frontier V) := by
    rw [← t.image_frontier]
    exact hUf.image t t.continuous.continuousOn
  have aKY : Disjoint (frontier U) (frontier V) := by
    rw [← t.image_frontier]
    exact hdis
  have hcl : closure V = (fun x => v + x) '' closure U :=
    (t.image_closure U).symm
  rcases abSO hU hV hUb hVb hUc hVc hUf hVf aKY
      with h | h | h
  · rwa [hcl] at h
  · exact (abSP hB
      (hUc.nonempty.mono subset_closure) hv (hcl ▸ h)).elim
  · exact (rmX hB
      (hUc.nonempty.mono subset_closure) hv (hcl ▸ h)).elim
theorem kcE [FiniteDimensional ℝ E]
    {A : Type*} [AddGroup A] (p : E →+ A)
    {U : Set E} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : IsConnected U) (hUf : IsConnected (frontier U))
    (hp : InjOn p (frontier U)) : InjOn p (closure U) := by
  intro x hx y hy hxy
  by_contra hne
  let v := x - y
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hpv : p v = 0 := by simp only [v, map_sub, hxy, sub_self]
  have hdis : Disjoint (frontier U) ((fun z => v + z) '' frontier U) := by
    apply Set.disjoint_left.mpr
    rintro z hz ⟨w, hw, hwz⟩
    have hzw : z = w := hp hz hw (by rw [← hwz, map_add, hpv, zero_add])
    apply hv
    exact add_right_cancel (show v + w = 0 + w by simpa only [zero_add] using hwz.trans hzw)
  have ahJ := abSQ hU hUb hUc hUf hv hdis
  exact Set.disjoint_left.mp ahJ hx ⟨y, hy, sub_add_cancel x y⟩
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ))
abbrev lY := (ι → ℝ) × ((κ → ℝ) ⧸ L.toAddSubgroup)
def p7 : Set (lY ι κ L) :=
  closedBall (0 : ι → ℝ) 1 ×ˢ univ
abbrev abh :=
  closedBall (0 : ι → ℝ) 1 × ((κ → ℝ) ⧸ L.toAddSubgroup)
def agD : Set (abh ι κ L) :=
  {a : closedBall (0 : ι → ℝ) 1 | ‖(a : ι → ℝ)‖ = 1} ×ˢ univ
def aoO :
    p7 ι κ L ≃ₜ abh ι κ L :=
  (Homeomorph.Set.prod (closedBall (0 : ι → ℝ) 1)
    (univ : Set ((κ → ℝ) ⧸ L.toAddSubgroup))).trans
    ((Homeomorph.refl (closedBall (0 : ι → ℝ) 1)).prodCongr
      (Homeomorph.Set.univ ((κ → ℝ) ⧸ L.toAddSubgroup)))
def acD
    (f : C(abh ι κ L, abh ι κ L)) :
    C(p7 ι κ L, p7 ι κ L) :=
  let q := aoO ι κ L
  (⟨q.symm, q.symm.continuous⟩ :
    C(abh ι κ L, p7 ι κ L)).comp
      (f.comp ⟨q, q.continuous⟩)
def bjS
    (g : abh ι κ L ≃ₜ abh ι κ L) :
    p7 ι κ L ≃ₜ p7 ι κ L :=
  ((aoO ι κ L).trans g).trans
    (aoO ι κ L).symm
structure aex {α : Type*}
    (d : α → Qa (lY ι κ L) (Fin 3 → ℝ)) :
    Prop where
  domain : j3 d (p7 ι κ L)
  cMT : ∀ j, ∃ a : (Fin 3 → ℝ) ≃ᴬ[ℝ] ((ι → ℝ) × (κ → ℝ)),
    ∀ z ∈ (d j).target,
      (d j).symm z = ((a z).1, QuotientAddGroup.mk (a z).2)
end PoincareMT.aY
end
section
open Set Topology Geometry
universe u v w
namespace PoincareMT.aY
theorem abMc
    {M : Type u} {E : Type v} {ι : Type w}
    [Qc M] [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E]
    (c : ι → Qa M E)
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz E)
    (d : Qa M E) (Q : Set M) (hQ : Qe Q)
    (hQO : Q ⊆ (⋃ i, (c i).source) ∩ d.source)
    (cf0 : ∀ (X : Type u) [Qc X] [T2Space X]
      [LocallyCompactSpace X] (a : ι → Qa X E),
      (∀ i j, (a i).symm.trans (a j) ∈ jz E) →
      (⋃ i, (a i).source) = univ →
      ∀ (b : Qa X E), b.source = univ →
      ∀ K : Set X, Qe K →
      ∃ (G : X ≃ₜ X) (U S : Set X), IsOpen U ∧ Qe S ∧
        EqOn G id Sᶜ ∧ K ⊆ U ∧
        ∀ i, k7 ((b ∘ G) ∘ (a i).symm)
          ((a i).target ∩ (a i).symm ⁻¹' U)) :
    Nonempty (OpenPartialHomeomorph.rlu c d Q) := by
  classical
  let O : TopologicalSpace.Opens M :=
    ⟨(⋃ i, (c i).source) ∩ d.source,
      (isOpen_iUnion fun i => (c i).open_source).inter d.open_source⟩
  by_cases hO : Nonempty O
  · let a : ι → Qa O E := fun i => (c i).subtypeRestr hO
    let b : Qa O E := d.subtypeRestr hO
    have hb : b.source = univ := by
      ext x
      simp only [b, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage,
        mem_univ, iff_true]
      exact x.property.2
    let : T2Space O := (b.isOpenEmbedding hb).isEmbedding.t2Space
    let : LocallyCompactSpace O := (b.isOpenEmbedding hb).locallyCompactSpace
    have hac : ∀ i j, (a i).symm.trans (a j) ∈ jz E := by
      intro i j
      apply (jz E).mem_of_eqOnSource
        (closedUnderRestriction' (lV i j)
          ((c i).isOpen_inter_preimage_symm O.isOpen))
      exact OpenPartialHomeomorph.subtypeRestr_symm_trans_subtypeRestr hO (c i) (c j)
    have ha : (⋃ i, (a i).source) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨i, hi⟩ := mem_iUnion.mp x.property.1
      exact mem_iUnion.mpr ⟨i, by
        simpa only [a, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hi⟩
    let Q0 : Set O := ((↑) : O → M) ⁻¹' Q
    have hQ0 : Qe Q0 :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hQ
        (fun x hx => ⟨⟨x, hQO hx⟩, rfl⟩)
    obtain ⟨G, U, S, hU, hS, hfix, hQU, hpl⟩ := cf0 O a hac ha b hb Q0 hQ0
    let N : Set M := ((↑) : O → M) '' U
    let T : Set M := ((↑) : O → M) '' S
    let coordinates : M → E := fun x =>
      if hx : x ∈ (O : Set M) then d (G ⟨x, hx⟩) else d x
    have hN : IsOpen N := O.isOpen.isOpenMap_subtype_val U hU
    refine ⟨{
      neighborhood := N
      a5x := hN
      bem := ?_
      iOV := ?_
      support := T
      f3e := hS.image continuous_subtype_val
      support_subset := ?_
      correction := G
      fixed := ?_
      coordinates := coordinates
      bLe := ?_
      m6n := ?_ }⟩
    · intro x hx
      exact ⟨⟨x, hQO hx⟩, hQU hx, rfl⟩
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · rintro _ ⟨x, _, rfl⟩
      exact x.property
    · intro x hx
      exact hfix (fun hxs => hx ⟨x, hxs, rfl⟩)
    · intro x
      have xQ : (x : M) ∈ (O : Set M) := x.property
      dsimp only [coordinates]
      rw [dif_pos xQ]
      exact congrArg (fun z : O => d (G z)) (Subtype.ext rfl)
    · intro i
      have htarget : (c i).target ∩ (c i).symm ⁻¹' N =
          (a i).target ∩ (a i).symm ⁻¹' U := by
        ext y
        constructor
        · rintro ⟨hy, x, hxU, hxy⟩
          have hyO : (c i).symm y ∈ (O : Set M) := hxy ▸ x.property
          have hya : y ∈ (a i).target := by
            refine ⟨hy, ?_⟩
            change (c i).symm y ∈ (O.openPartialHomeomorphSubtypeCoe hO).target
            rwa [O.openPartialHomeomorphSubtypeCoe_target]
          refine ⟨hya, ?_⟩
          have heq : (a i).symm y = x :=
            Subtype.ext (((c i).subtypeRestr_symm_apply hO hya).trans hxy.symm)
          simpa only [mem_preimage, heq] using hxU
        · intro hy
          refine ⟨(c i).subtypeRestr_target_subset hO hy.1, ?_⟩
          exact ⟨(a i).symm y, hy.2, (c i).subtypeRestr_symm_apply hO hy.1⟩
      have rlw := hpl i
      rw [← htarget] at rlw
      apply rlw.congr
      intro y hy
      have hya : y ∈ (a i).target := (htarget.subset hy).1
      have hval : ((a i).symm y : M) = (c i).symm y :=
        (c i).subtypeRestr_symm_apply hO hya
      have hyO : (c i).symm y ∈ (O : Set M) := hval ▸ ((a i).symm y).property
      change d (G ((a i).symm y)) = coordinates ((c i).symm y)
      rw [show coordinates ((c i).symm y) = d (G ⟨(c i).symm y, hyO⟩) by
        simp only [coordinates, dif_pos hyO]]
      exact congrArg (fun x : O => d (G x)) (Subtype.ext hval)
  · refine ⟨{
      neighborhood := ∅
      a5x := isOpen_empty
      bem := ?_
      iOV := empty_subset _
      support := ∅
      f3e := isCompact_empty
      support_subset := empty_subset _
      correction := Homeomorph.refl _
      fixed := fun _ _ => rfl
      coordinates := d
      bLe := fun _ => rfl
      m6n := ?_ }⟩
    · intro x hx
      exact False.elim (hO ⟨⟨x, hQO hx⟩⟩)
    · intro i x hx
      exact False.elim hx.2
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X Y E : Type*} [Qc X] [Qc Y]
  [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
  {ι κ : Type*} {R : Set X} {T : Set Y} {U : Set R}
theorem aIT.duM
    {d : ι → Qa X (Fin 3 → ℝ)}
    {e : κ → Qa Y (Fin 3 → ℝ)}
    {f : C(R, T)} (hf : aIT d e f U)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (q : E → R) (hq : ContinuousOn q K.space)
    (akv : e5 d (fun x => (q x : X)) K.space)
    (hqU : MapsTo q K.space U) :
    e5 e (fun x => (f (q x) : Y)) K.space := by
  refine ⟨(continuous_subtype_val.comp f.continuous).comp_continuousOn hq, ?_⟩
  intro x
  obtain ⟨j, J, V, hJ, hJK, hV, hxV, hVJ, hqJ, abIJ⟩ := akv.coordinates x
  obtain ⟨j', i', L, W, F, _, hW, hxW, _, hWd, hWL, _, _, hF, aos⟩ :=
    hf.coordinates (q x) (hqU x.property)
  let O : Set K.space := V ∩ (fun y : K.space => q y) ⁻¹' W
  have hO : IsOpen O := hV.inter (hW.preimage
    (hq.comp_continuous continuous_subtype_val (fun y => y.property)))
  obtain ⟨N, V', hN, hNK, hV', hxV', iV6, hNO⟩ :=
    K.a7f hK x hO ⟨hxV, hxW⟩
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hVJ (mem_image_of_mem Subtype.val
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1)
  have hqW (y : E) (hy : y ∈ N.space) : q y ∈ W :=
    (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
  have hqj (y : E) (hy : y ∈ N.space) : (q y : X) ∈ (d j).source :=
    hqJ (hNJ hy)
  have m4L (y : E) (hy : y ∈ N.space) : (q y : X) ∈ (d j').source :=
    hWd (hqW y hy)
  have hqL (y : E) (hy : y ∈ N.space) : d j' (q y) ∈ L.space :=
    hWL (mem_image_of_mem ((d j') ∘ (Subtype.val : R → X)) (hqW y hy))
  have apo := ((aTW _ _).mp
    (hf.bh2.compatible j j')).1
  have jU := apo.afH
    (abIJ.restrict N hN hNJ) (by
      intro y hy
      change d j (q y) ∈ (d j).target ∧ (d j).symm (d j (q y)) ∈ (d j').source
      exact ⟨(d j).mapsTo (hqj y hy), by rw [(d j).left_inv (hqj y hy)]; exact m4L y hy⟩)
  have abIK : fF (fun y => d j' (q y)) N.space :=
    jU.congr (by
      intro y hy
      change d j' ((d j).symm (d j (q y))) = d j' (q y)
      rw [(d j).left_inv (hqj y hy)])
  refine ⟨i', N, V', hN, hNK, hV', hxV', iV6, ?_, ?_⟩
  · intro y hy
    exact (aos (q y) (m4L y hy) (hqL y hy)).1
  · exact (hF.comp abIK hqL).congr (by
      intro y hy
      exact (aos (q y) (m4L y hy) (hqL y hy)).2)
theorem aIT.dIF
    {d : ι → Qa X (Fin 3 → ℝ)}
    {e : κ → Qa Y (Fin 3 → ℝ)}
    {f : C(R, T)} (hf : aIT d e f U)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (q : E → R) (hq : ContinuousOn q K.space)
    (akv : e5 d (fun x => (q x : X)) K.space)
    (hqU : MapsTo q K.space U)
    (i0 : κ) (himage : ∀ x ∈ K.space, (f (q x) : Y) ∈ (e i0).source) :
    fF (fun x => e i0 (f (q x))) K.space := by
  have hcomp := hf.duM K hK q hq akv hqU
  apply K.duf hK
  intro x
  obtain ⟨i, N, V, _, hNK, hV, hxV, hVN, hfi, aae⟩ := hcomp.coordinates x
  have apo := ((aTW _ _).mp
    (hf.ciT.compatible i i0)).1
  have akj := apo.afH aae (by
    intro y hy
    change e i (f (q y)) ∈ (e i).target ∧
      (e i).symm (e i (f (q y))) ∈ (e i0).source
    exact ⟨(e i).mapsTo (hfi hy), by
      rw [(e i).left_inv (hfi hy)]
      exact himage y (hNK hy)⟩)
  have nT : fF (fun y => e i0 (f (q y))) N.space :=
    akj.congr (by
      intro y hy
      change e i0 ((e i).symm (e i (f (q y)))) = e i0 (f (q y))
      rw [(e i).left_inv (hfi hy)])
  obtain ⟨J, hJ, hJN, hJF⟩ := nT
  exact ⟨J, V, hJ, hV, hxV, fun y hy => hJN.symm.subset (hVN hy), hJF⟩
end PoincareMT.aY
end
section
universe u v w
open Set
namespace PoincareMT.aY
variable {X : Type u} [Qc X]
  {ι : Type v} {κ : Type w}
def dhz [T2Space X]
    (e : ι → Qa X (Fin 3 → ℝ))
    (d : κ → Qa X (Fin 3 → ℝ)) (R : Set X) : Prop :=
  Qe R → j3 e R → j3 d R →
    ∀ U : Set R, IsOpen U → (Subtype.val : R → X) ⁻¹' frontier R ⊆ U →
      aIT e d (ContinuousMap.id R) U →
        ∃ phi : C(R, R), aa8 e d phi ∧
          phi ⁻¹' ((Subtype.val : R → X) ⁻¹' frontier R) =
            (Subtype.val : R → X) ⁻¹' frontier R ∧
          Nonempty ((ContinuousMap.id R).HomotopyRel phi
            ((Subtype.val : R → X) ⁻¹' frontier R))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qd E] [Qg ℝ E]
theorem abG7 [FiniteDimensional ℝ E]
    {Z : E → ℝ} {T : Set E} (hZ : fF Z T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ T, ∀ y ∈ T,
      |Z x - Z y| ≤ L * ‖x - y‖ := by
  obtain ⟨K, hK, hconv, hTK⟩ := hZ.isCompact.bYC
  obtain ⟨f, hf, heq, _, _⟩ := hZ.ds8 K hK
    (hTK.trans interior_subset) isOpen_univ (subset_univ T)
  obtain ⟨L, hL⟩ := hf.exists_lipschitzOnWith hconv
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro x hx y hy
  have h := hL.dist_le_mul x (interior_subset (hTK hx)) y (interior_subset (hTK hy))
  simpa only [heq hx, heq hy, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using h
theorem abEU {Q : Type*} (F : Q × (ℝ × ℝ) → E)
    (B : Set Q) (I J : Set ℝ) (v : E) (g : ℝ → ℝ)
    (hF : InjOn F (B ×ˢ (I ×ˢ J)))
    {L k : ℝ} (hL : 0 ≤ L)
    (adx : ∀ x ∈ B ×ˢ (I ×ˢ J), ∀ y ∈ B ×ˢ (I ×ˢ J),
      |x.2.2 - y.2.2| ≤ L * ‖F x - F y‖)
    (hg : MapsTo g J I)
    (dL9 : ∀ z ∈ J, ∀ w ∈ J, |g z - g w| ≤ k * |z - w|)
    (cQ : L * ‖v‖ * k < 1) :
    InjOn (fun p : Q × ℝ => F (p.1, (g p.2, p.2)) - g p.2 • v)
      (B ×ˢ J) := by
  rintro ⟨p, z⟩ hp ⟨q, w⟩ hq heq
  have hp' : (p, (g z, z)) ∈ B ×ˢ (I ×ˢ J) := ⟨hp.1, hg hp.2, hp.2⟩
  have hq' : (q, (g w, w)) ∈ B ×ˢ (I ×ˢ J) := ⟨hq.1, hg hq.2, hq.2⟩
  have hdiff : F (p, (g z, z)) - F (q, (g w, w)) = (g z - g w) • v := by
    change F (p, (g z, z)) - g z • v = F (q, (g w, w)) - g w • v at heq
    rw [sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp heq
  have bXe := adx _ hp' _ hq'
  change |z - w| ≤ L * ‖F (p, (g z, z)) - F (q, (g w, w))‖ at bXe
  rw [hdiff, norm_smul, Real.norm_eq_abs] at bXe
  have hbound : |z - w| ≤ (L * ‖v‖ * k) * |z - w| := by
    calc
      |z - w| ≤ L * (|g z - g w| * ‖v‖) := bXe
      _ ≤ L * ((k * |z - w|) * ‖v‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (dL9 z hp.2 w hq.2) (norm_nonneg v)) hL
      _ = (L * ‖v‖ * k) * |z - w| := by ring
  have hzw : z = w := by
    have hzero : |z - w| = 0 := by nlinarith [abs_nonneg (z - w)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  subst w
  have hvalue : F (p, (g z, z)) = F (q, (g z, z)) := by
    simpa only [sub_add_cancel] using congrArg (fun x : E => x + g z • v) heq
  have kL : (p, (g z, z)) = (q, (g z, z)) := hF hp' hq' hvalue
  have hpq : p = q := congrArg (fun u : Q × (ℝ × ℝ) => u.1) kL
  exact congrArg (fun u : Q => (u, z)) hpq
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.iYz
    (T : aqk R D b) :
    ∃ hi : InjOn T.inverse T.disk.space,
      (T.bzs.afc hi).space = Cube := by
  have hi : InjOn T.inverse T.disk.space := by
    intro x hx y hy hxy
    have hxD := T.beI.subset hx
    have hyD := T.beI.subset hy
    have he : b.symm ⟨x, hxD⟩ = b.symm ⟨y, hyD⟩ := by
      apply Subtype.ext
      exact (T.inverse_eq ⟨x, hxD⟩).symm.trans
        (hxy.trans (T.inverse_eq ⟨y, hyD⟩))
    exact congrArg Subtype.val (b.symm.injective he)
  refine ⟨hi, ?_⟩
  rw [T.bzs.akX]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [T.inverse_eq ⟨x, T.beI.subset hx⟩]
    exact (b.symm ⟨x, T.beI.subset hx⟩).property
  · intro x hx
    refine ⟨b ⟨x, hx⟩, T.beI.symm.subset (b ⟨x, hx⟩).property, ?_⟩
    exact (T.inverse_eq (b ⟨x, hx⟩)).trans
      (congrArg Subtype.val (b.symm_apply_apply ⟨x, hx⟩))
private theorem abQk
    (T : aqk R D b)
    (hi : InjOn T.inverse T.disk.space) {s : Finset E} (hs : s ∈ T.disk.faces)
    {t : Finset V2} (ht : t ∈ (T.bzs.afc hi).faces)
    (hst : s.image T.inverse ⊆ t) (htcard : t.card = 3) :
    ∃ u ∈ T.disk.faces, s ⊆ u ∧ u.card = 3 ∧ u.image T.inverse = t := by
  classical
  rw [T.bzs.aq0] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  refine ⟨u, hu, ?_, ?_, rfl⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hst (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    exact hi (T.disk.subset_space hu hy) (T.disk.subset_space hs hx) hyx ▸ hy
  · exact (Finset.card_image_iff.mpr (hi.mono (T.disk.subset_space hu))).symm.trans htcard
theorem aqk.cE2
    (T : aqk R D b) {s : Finset E} (hs : s ∈ T.disk.faces) :
    s.card ≤ 3 := by
  classical
  obtain ⟨hi, _⟩ := T.iYz
  let L := T.bzs.afc hi
  have hsL : s.image T.inverse ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨s, hs, rfl⟩
  have hcard := (L.indep hsL).card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have himage : (s.image T.inverse).card = s.card :=
    Finset.card_image_iff.mpr (hi.mono (T.disk.subset_space hs))
  simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, himage] using hcard
theorem aqk.gW1
    (T : aqk R D b) {s : Finset E} (hs : s ∈ T.disk.faces) :
    ∃ t ∈ T.disk.faces, s ⊆ t ∧ t.card = 3 := by
  classical
  obtain ⟨hi, oD⟩ := T.iYz
  let L := T.bzs.afc hi
  have hL := T.bzs.apx hi (T.finite.subset T.aQa)
  have hsL : s.image T.inverse ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨s, hs, rfl⟩
  have hcv : Convex ℝ L.space := oD.symm ▸ convex_closedBall (0 : V2) 1
  have hint : (interior L.space).Nonempty := by
    rw [oD, interior_closedBall']
    exact ⟨0, mem_ball_self zero_lt_one⟩
  obtain ⟨t, ht, hst, htc⟩ := L.fxg hL hcv hint hsL
  obtain ⟨u, hu, hsu, huc, _⟩ := abQk T hi hs ht hst (by simpa using htc)
  exact ⟨u, hu, hsu, huc⟩
theorem aqk.riz
    (T : aqk R D b)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hscard : s.card = 2)
    (fq : convexHull ℝ (s : Set E) ⊆ frontier R) :
    ∃ t ∈ T.disk.faces, s ⊆ t ∧ t.card = 3 ∧
      ∀ u ∈ T.disk.faces, s ⊆ u → u.card = 3 → u = t := by
  classical
  obtain ⟨hi, oD⟩ := T.iYz
  let L := T.bzs.afc hi
  let q := s.image T.inverse
  have hq : q ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨s, hs, rfl⟩
  have hqc : q.card = Module.finrank ℝ V2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hscard] using
      (Finset.card_image_iff.mpr (hi.mono (T.disk.subset_space hs)))
  have aCe : convexHull ℝ (q : Set V2) ⊆ frontier L.space := by
    intro y hy
    have eyl : y ∈ T.inverse '' convexHull ℝ (s : Set E) := by
      rw [T.bzs.image_convexHull hs]
      simpa only [q, Finset.coe_image] using hy
    obtain ⟨x, hx, rfl⟩ := eyl
    have hxD := T.beI.subset (T.disk.convexHull_subset_space hs hx)
    have ciq : (b.symm ⟨x, hxD⟩ : V2) ∈ sphere 0 1 :=
      (kZ (b.symm ⟨x, hxD⟩)).mp (by simpa only [b.apply_symm_apply] using fq hx)
    rw [oD, frontier_closedBall', T.inverse_eq ⟨x, hxD⟩]
    exact ciq
  obtain ⟨t, ht, hst, htc⟩ := T.gW1 hs
  refine ⟨t, ht, hst, htc, ?_⟩
  intro u hu hsu huc
  by_contra hne
  have htL : t.image T.inverse ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨t, ht, rfl⟩
  have huL : u.image T.inverse ∈ L.faces := by
    rw [T.bzs.aq0]
    exact ⟨u, hu, rfl⟩
  have m6Q : (t.image T.inverse).card = Module.finrank ℝ V2 + 1 := by
    simpa [htc] using Finset.card_image_iff.mpr (hi.mono (T.disk.subset_space ht))
  have hucL : (u.image T.inverse).card = Module.finrank ℝ V2 + 1 := by
    simpa [huc] using Finset.card_image_iff.mpr (hi.mono (T.disk.subset_space hu))
  have eS3 : t.image T.inverse ≠ u.image T.inverse := by
    intro he
    apply hne
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp
        (he.symm ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      exact hi (T.disk.subset_space ht hy) (T.disk.subset_space hu hx) hyx ▸ hy
    · intro x hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp
        (he ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      exact hi (T.disk.subset_space hu hy) (T.disk.subset_space ht hx) hyx ▸ hy
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (q : Set V2))
    (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hq)).convexHull
  have aB5 := L.fte hqc htL huL m6Q hucL
    (Finset.image_subset_image hst) (Finset.image_subset_image hsu) eS3 hy
  exact (aCe (intrinsicInterior_subset hy)).2 aB5
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι G : Type*} [Qc X]
  [Qd G] [Qg ℝ G] [FiniteDimensional ℝ G]
theorem oG.abOj
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (c : Qa X V3)
    (lV : ∀ i, (e i).symm.trans c ∈ jz V3)
    {g : G → V3} {U : Set G} (hg : k7 g U)
    (hgt : MapsTo g U c.target) (himage : ∀ y ∈ U, c.symm (g y) ∈ S) :
    ∃ q : G → V3, k7 q U ∧
      ∀ y (hy : y ∈ U), q y =
        (s.parametrization.symm ⟨c.symm (g y), himage y hy⟩ : V3) := by
  classical
  let q : G → V3 := fun y => if hy : y ∈ U then
    (s.parametrization.symm ⟨c.symm (g y), himage y hy⟩ : V3) else 0
  have abR (y : G) (hy : y ∈ U) : q y =
      (s.parametrization.symm ⟨c.symm (g y), himage y hy⟩ : V3) := by
    simp only [q, dif_pos hy]
  have hq : ContinuousOn q U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun y : U => c.symm (g y)) :=
      c.continuousOn_invFun.comp_continuous hg.continuousOn.domRestrict
        (fun y => hgt y.property)
    have hs : Continuous (fun y : U =>
        (⟨c.symm (g y), himage y y.property⟩ : S)) := hc.subtype_mk _
    exact (continuous_subtype_val.comp (s.parametrization.symm.continuous.comp hs)).congr
      (fun y => (abR y y.property).symm)
  have hinj : InjOn s.map (Metric.sphere (0 : V3) 1) := by
    intro y hy z hz h
    have heq : s.parametrization ⟨y, hy⟩ = s.parametrization ⟨z, hz⟩ :=
      Subtype.ext ((s.map_eq ⟨y, hy⟩).symm.trans (h.trans (s.map_eq ⟨z, hz⟩)))
    exact congrArg Subtype.val (s.parametrization.injective heq)
  refine ⟨q, s.afd.gRy hinj c ?_
    hg hq ?_ hgt ?_, abR⟩
  · intro i
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz V3).symm (lV i)
  · intro y hy
    rw [abR y hy]
    exact (s.parametrization.symm ⟨c.symm (g y), himage y hy⟩).property
  · intro y hy
    rw [abR y hy]
    exact (s.map_eq (s.parametrization.symm ⟨c.symm (g y), himage y hy⟩)).trans
      (congrArg Subtype.val (s.parametrization.apply_symm_apply _))
end PoincareMT.aY
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
  (b : Qa cZ A.carrier)
  (hb : Qf (𝓡 3) (𝓡 3) ∞ b b.source)
  (hbi : Qf (𝓡 3) (𝓡 3) ∞ b.symm b.target)
  {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
  (hdom : Metric.ball (0 : cZ) (1 + a) ⊆ b.source)
noncomputable def kbg : ahm A := by
  let e := bni 1 a ha ha1
  let f : cZ → A.carrier := b ∘ e
  let g : A.carrier → cZ := e.symm ∘ b.symm
  have he : MapsTo e (Metric.ball 0 2) b.source := by
    intro x hx
    apply hdom
    rw [← gPU ha ha1]
    exact mem_image_of_mem e hx
  have hf : Qf (𝓡 3) (𝓡 3) ∞ f (Metric.ball 0 2) :=
    hb.comp e.contMDiff.contMDiffOn he
  have htarget : f '' Metric.ball 0 2 ⊆ b.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact b.map_source (he hx)
  have hg : Qf (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    e.symm.contMDiff.comp_contMDiffOn (hbi.mono htarget)
  have hleft : LeftInvOn g f (Metric.ball 0 2) := by
    intro x hx
    change e.symm (b.symm (b (e x))) = x
    rw [b.left_inv (he hx), e.symm_apply_apply]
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
theorem aags :
    (kbg b hb hbi ha ha1 hdom).closedBall =
      b '' Metric.closedBall 0 1 := by
  change (b ∘ bni 1 a ha ha1) '' Metric.closedBall 0 1 = _
  rw [image_comp, kaW ha ha1]
theorem aagt :
    (kbg b hb hbi ha ha1 hdom).map '' Metric.ball 0 2 =
      b '' Metric.ball 0 (1 + a) := by
  change (b ∘ bni 1 a ha ha1) '' Metric.ball 0 2 = _
  rw [image_comp, gPU ha ha1]
theorem aagu (z : aZ) {t : ℝ}
    (ht : 1 / 2 ≤ t) :
    (kbg b hb hbi ha ha1 hdom).map (t • z.val) =
      b ((1 + a * (t - 1)) • z.val) := by
  change b (bni 1 a ha ha1 (t • z.val)) = _
  rw [gPV ha ha1 z t ht]
include hb hbi in
theorem qGt
    (hbs : Metric.closedBall 0 1 ⊆ b.source) :
    ∃ (a : ℝ) (B : ahm A),
      0 < a ∧ a < 1 ∧ B.closedBall = b '' Metric.closedBall 0 1 ∧
      B.map '' Metric.ball 0 2 ⊆ b.target ∧
      ∀ (z : aZ) (t : ℝ), 1 / 2 ≤ t →
        B.map (t • z.val) = b ((1 + a * (t - 1)) • z.val) := by
  obtain ⟨a, ha, ha1, hdom⟩ := ka9 zero_lt_one b.open_source hbs
  refine ⟨a, kbg b hb hbi ha ha1 hdom, ha, ha1,
    aags b hb hbi ha ha1 hdom, ?_,
    fun z _ ht => aagu b hb hbi ha ha1 hdom z ht⟩
  rw [aagt]
  rintro _ ⟨x, hx, rfl⟩
  exact b.map_source (hdom hx)
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qc M]
  [ChartedSpace (Qb ℝ (Fin 3)) M]
noncomputable def kbp {kind : bkU} {p : akp}
    {U : Set M} (C : aRl kind p U) :
    letI := C.az6
    U ≃ₜ C.model := by
  letI := C.az6
  letI := C.aEV
  letI := C.aKT
  exact {
    toFun := fun x => C.forward x.val
    invFun := fun y => ⟨C.inverse y, C.auh y⟩
    left_inv := fun x => Subtype.ext (C.tA x.val x.property)
    right_inv := C.z7
    continuous_toFun := C.aa6.continuousOn.domRestrict
    continuous_invFun := (contMDiffOn_univ.mp C.yF).continuous.subtype_mk _ }
theorem aaif {p : akp} {U : Set M}
    (C : aRl .euclidean p U) : IsConnected U := by
  let := C.az6
  let e : U ≃ₜ ULift.{u} (Qb ℝ (Fin 3)) :=
    (kbp C).trans C.aXi
  let : ConnectedSpace U := e.connectedSpace_iff.mpr inferInstance
  exact isConnected_iff_connectedSpace.mpr inferInstance
theorem aaig {p : akp} {U : Set M}
    (C : aRl .euclidean p U) : ¬ Qe U := by
  intro hU
  let := C.az6
  let e : U ≃ₜ Qb ℝ (Fin 3) :=
    ((kbp C).trans C.aXi).trans Homeomorph.ulift
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let : CompactSpace (Qb ℝ (Fin 3)) := e.compactSpace
  exact noncompact_univ (Qb ℝ (Fin 3)) isCompact_univ
end PoincareMT.M38
end
section
open Set Topology
universe u
namespace PoincareMT.M38
variable {S : Type u} [Qc S]
def b2T (x : S × Set.Ioo (0 : ℝ) 1) : ℝ := x.2.val
theorem mzz :
    Continuous (b2T (S := S)) :=
  continuous_subtype_val.comp continuous_snd
theorem mzA {K : Set (S × Set.Ioo (0 : ℝ) 1)}
    (hK : Qe K) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
      ∀ x ∈ K, a < b2T x ∧ b2T x < b := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, by simp⟩
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne mzz.continuousOn
  obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne mzz.continuousOn
  have hx0 : 0 < b2T x := x.2.property.1
  have hy1 : b2T y < 1 := y.2.property.2
  have hxy : b2T x ≤ b2T y := hmin hy
  refine ⟨b2T x / 2, (b2T y + 1) / 2,
    by linarith, by linarith, by linarith, ?_⟩
  intro z hz
  have hl : b2T x ≤ b2T z := hmin hz
  have hu : b2T z ≤ b2T y := hmax hz
  constructor <;> linarith
theorem qER [CompactSpace S] {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) :
    Qe {x : S × Set.Ioo (0 : ℝ) 1 |
      a ≤ b2T x ∧ b2T x ≤ b} := by
  let f : S × Set.Icc a b → S × Set.Ioo (0 : ℝ) 1 :=
    fun x => (x.1, ⟨x.2.val, ha.trans_le x.2.property.1, x.2.property.2.trans_lt hb⟩)
  have hf : Continuous f :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hr : Set.range f = {x | a ≤ b2T x ∧ b2T x ≤ b} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2.property
    · intro hx
      exact ⟨(x.1, ⟨x.2.val, hx⟩), rfl⟩
  rw [← hr]
  exact isCompact_range hf
theorem qES [CompactSpace S] {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    Qe {x : S × Set.Ioo (0 : ℝ) 1 | b2T x = a} := by
  convert qER (S := S) ha.1 ha.2 using 1
  ext x
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
theorem qET [PreconnectedSpace S] {a : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsPreconnected {x : S × Set.Ioo (0 : ℝ) 1 | b2T x < a} ∧
      IsPreconnected {x : S × Set.Ioo (0 : ℝ) 1 | a < b2T x} := by
  let DL : Set (S × ℝ) := (Set.univ : Set S) ×ˢ Set.Ioo (0 : ℝ) a
  let DR : Set (S × ℝ) := (Set.univ : Set S) ×ˢ Set.Ioo a 1
  let : PreconnectedSpace DL :=
    Subtype.preconnectedSpace
      (isPreconnected_univ.prod
        (isPreconnected_Ioo : IsPreconnected (Set.Ioo (0 : ℝ) a)))
  let : PreconnectedSpace DR :=
    Subtype.preconnectedSpace
      (isPreconnected_univ.prod
        (isPreconnected_Ioo : IsPreconnected (Set.Ioo a 1)))
  let gL : DL → S × Set.Ioo (0 : ℝ) 1 := fun x =>
    (x.1.1, ⟨x.1.2, x.2.2.1, x.2.2.2.trans ha.2⟩)
  let gR : DR → S × Set.Ioo (0 : ℝ) 1 := fun x =>
    (x.1.1, ⟨x.1.2, ha.1.trans x.2.2.1, x.2.2.2⟩)
  have hgL : Continuous gL := by fun_prop
  have hgR : Continuous gR := by fun_prop
  have hL :
      Set.range gL = {x : S × Set.Ioo (0 : ℝ) 1 | b2T x < a} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property.2.2
    · intro hx
      exact ⟨⟨(x.1, x.2.val), Set.mem_univ _, x.2.property.1, hx⟩, rfl⟩
  have hR :
      Set.range gR = {x : S × Set.Ioo (0 : ℝ) 1 | a < b2T x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property.2.1
    · intro hx
      exact ⟨⟨(x.1, x.2.val), Set.mem_univ _, hx, x.2.property.2⟩, rfl⟩
  constructor
  · rw [← hL]
    simpa only [Set.image_univ] using isPreconnected_univ.image gL hgL.continuousOn
  · rw [← hR]
    simpa only [Set.image_univ] using isPreconnected_univ.image gR hgR.continuousOn
theorem z7I [CompactSpace S] [ConnectedSpace S]
    [T2Space S] {K : Set (S × Set.Ioo (0 : ℝ) 1)}
    (hK : Qe K) (hne : K.Nonempty) :
    IsEmpty ((Kᶜ : Set (S × Set.Ioo (0 : ℝ) 1)) ≃ₜ (S × Set.Ioo (0 : ℝ) 1)) := by
  classical
  refine ⟨fun e => ?_⟩
  let C := S × Set.Ioo (0 : ℝ) 1
  let q : C → ℝ := b2T
  have hq : Continuous q := mzz
  obtain ⟨a, b, ha, hab, hb, hKb⟩ := mzA hK
  have ha1 : a < 1 := hab.trans hb
  have hb0 : 0 < b := ha.trans hab
  let E : Set C := {x | q x = a} ∪ {x | q x = b}
  have hE : Qe E :=
    (qES ⟨ha, ha1⟩).union (qES ⟨hb0, hb⟩)
  have hEW : E ⊆ Set.range (Subtype.val : (Kᶜ : Set C) → C) := by
    intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    intro hxK
    have h := hKb x hxK
    rcases hx with hx | hx <;> change q x = _ at hx <;> change a < q x ∧ q x < b at h <;>
      linarith
  have hEc : Qe (e '' ((Subtype.val : (Kᶜ : Set C) → C) ⁻¹' E)) :=
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hE hEW).image e.continuous
  obtain ⟨c, d, hc, hcd, hd, hEb⟩ := mzA hEc
  let f : C → C := fun x => (e.symm x).val
  have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let H : Set C := f '' {x | c ≤ q x ∧ q x ≤ d}
  let L : Set C := f '' {x | q x < c}
  let R : Set C := f '' {x | d < q x}
  have hH : Qe H := (qER hc hd).image hf
  have hEH : E ⊆ H := by
    intro x hx
    obtain ⟨w, hw⟩ := hEW hx
    have hwE : w ∈ (Subtype.val : (Kᶜ : Set C) → C) ⁻¹' E := by
      change (w : C) ∈ E
      rw [hw]
      exact hx
    have hew := hEb (e w) ⟨w, hwE, rfl⟩
    exact ⟨e w, ⟨hew.1.le, hew.2.le⟩,
      (congrArg Subtype.val (e.symm_apply_apply w)).trans hw⟩
  have hHK : ∀ x ∈ H, x ∉ K := by
    rintro x ⟨y, _, rfl⟩
    exact (e.symm y).property
  have hLH : ∀ x ∈ L, x ∉ H := by
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have hzy := hfi heq
    subst z
    exact not_lt_of_ge hz.1 hy
  have hRH : ∀ x ∈ R, x ∉ H := by
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
    have hzy := hfi heq
    subst z
    exact not_lt_of_ge hz.2 hy
  have hL : IsPreconnected L :=
    ((qET (S := S) ⟨hc, hcd.trans hd⟩).1).image f hf.continuousOn
  have hR : IsPreconnected R :=
    ((qET (S := S) ⟨hc.trans hcd, hd⟩).2).image f hf.continuousOn
  have hLa : ∀ x ∈ L, q x ≠ a := fun x hx heq => hLH x hx (hEH (Or.inl heq))
  have hLb : ∀ x ∈ L, q x ≠ b := fun x hx heq => hLH x hx (hEH (Or.inr heq))
  have hRa : ∀ x ∈ R, q x ≠ a := fun x hx heq => hRH x hx (hEH (Or.inl heq))
  have hRb : ∀ x ∈ R, q x ≠ b := fun x hx heq => hRH x hx (hEH (Or.inr heq))
  have hcover (x : C) (hx : x ∉ K) (hxH : x ∉ H) : x ∈ L ∨ x ∈ R := by
    let y := e ⟨x, hx⟩
    have hy : f y = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    by_cases hcy : q y < c
    · exact Or.inl ⟨y, hcy, hy⟩
    by_cases hyd : d < q y
    · exact Or.inr ⟨y, hyd, hy⟩
    exact (hxH ⟨y, ⟨le_of_not_gt hcy, le_of_not_gt hyd⟩, hy⟩).elim
  obtain ⟨v, w, hv, hvw, hw, hHb⟩ := mzA hH
  let s : S := Classical.choice inferInstance
  have hmin : 0 < min a v := lt_min ha hv
  have hmax : max b w < 1 := max_lt hb hw
  let low : C := (s, ⟨min a v / 2, by linarith, by linarith [min_le_left a v]⟩)
  let high : C := (s, ⟨(max b w + 1) / 2, by linarith [le_max_left b w],
    by linarith⟩)
  have nW : q low < a ∧ q low < v := by
    dsimp [low, q, b2T]
    constructor <;> linarith [min_le_left a v, min_le_right a v]
  have tW : b < q high ∧ w < q high := by
    dsimp [high, q, b2T]
    constructor <;> linarith [le_max_left b w, le_max_right b w]
  have gPE : low ∉ K := fun h => (not_lt_of_ge (hKb low h).1.le) nW.1
  have igj : high ∉ K := fun h => (not_lt_of_ge (hKb high h).2.le) tW.1
  have kaa : low ∉ H := fun h => (not_lt_of_ge (hHb low h).1.le) nW.2
  have z7J : high ∉ H := fun h => (not_lt_of_ge (hHb high h).2.le) tW.2
  have hmid (x : C) (hx : x ∉ K) (hax : a ≤ q x) (hxb : q x ≤ b) : x ∈ H := by
    by_contra hxH
    have hlL : low ∈ L → ∀ z ∈ L, q z < a := fun h =>
      fun z hz => hL.gt_of_ne hq.continuousOn hLa ⟨low, h, nW.1⟩ hz
    have hlR : low ∈ R → ∀ z ∈ R, q z < a := fun h =>
      fun z hz => hR.gt_of_ne hq.continuousOn hRa ⟨low, h, nW.1⟩ hz
    have hhL : high ∈ L → ∀ z ∈ L, b < q z := fun h =>
      fun z hz => hL.lt_of_ne hq.continuousOn hLb ⟨high, h, tW.1⟩ hz
    have hhR : high ∈ R → ∀ z ∈ R, b < q z := fun h =>
      fun z hz => hR.lt_of_ne hq.continuousOn hRb ⟨high, h, tW.1⟩ hz
    rcases hcover low gPE kaa with hl | hl <;>
      rcases hcover high igj z7J with hh | hh
    · have h := hlL hl high hh
      linarith [tW.1]
    · rcases hcover x hx hxH with h | h
      · exact not_lt_of_ge hax (hlL hl x h)
      · exact not_lt_of_ge hxb (hhR hh x h)
    · rcases hcover x hx hxH with h | h
      · exact not_lt_of_ge hxb (hhL hh x h)
      · exact not_lt_of_ge hax (hlR hl x h)
    · have h := hlR hl high hh
      linarith [tW.1]
  have hKopen : IsOpen K := by
    have heq : K = {x | a < q x ∧ q x < b} \ H := by
      ext x
      constructor
      · intro hx
        exact ⟨hKb x hx, fun hxH => hHK x hxH hx⟩
      · rintro ⟨hx, hxH⟩
        by_contra hxK
        exact hxH (hmid x hxK hx.1.le hx.2.le)
    rw [heq]
    have hopen : IsOpen ({x : C | a < q x} ∩ {x : C | q x < b}) :=
      (isOpen_lt continuous_const hq).inter (isOpen_lt hq continuous_const)
    exact hopen.sdiff hH.isClosed
  let : ConnectedSpace (Set.Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo zero_lt_one)
  let : ConnectedSpace C := inferInstance
  have myh : K = Set.univ := (IsClopen.eq_univ ⟨hK.isClosed, hKopen⟩ hne)
  exact gPE (myh.symm ▸ Set.mem_univ low)
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
attribute [local instance] dfE dHm
variable (B : ahm aQM.{u})
  (e : Diffeomorph (𝓡 3) (𝓡 3)
    aQM.{u}.carrier aQM.{u}.carrier ∞)
  (L : cZ ≃L[ℝ] cZ)
  (a : cZ)
noncomputable def fr2 (ρ : ℝ) (y : aQM.{u}.carrier) :
    cZ :=
  cDG L ρ ((e y).down - a)
noncomputable def fr3 (ρ : ℝ) (x : cZ) :
    aQM.{u}.carrier :=
  e.symm (ULift.up (a + cDH L ρ x))
variable {b ρ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
  (hsize : ‖(L : cZ →L[ℝ] cZ)‖ * b ≤ ρ)
  (hinner : ∀ x : cZ, ‖x‖ ≤ 5 / 4 →
    (e (B.map x)).down = a + L (b • x))
include hb hinner in
theorem mzI {y : aQM.{u}.carrier}
    (hy : y ∈ B.closedBallᶜ) :
    b < ‖L.symm ((e y).down - a)‖ := by
  have h : e y ∈ e '' B.closedBallᶜ := ⟨y, hy, rfl⟩
  rwa [qE3 B e L b hb a hinner] at h
include hb hρ hsize hinner
theorem kag {y : aQM.{u}.carrier}
    (hy : y ∈ B.closedBallᶜ) :
    bhX L * b < ‖fr2 e L a ρ y‖ :=
  z76 L hb hρ (hsize.trans (by nlinarith))
    (mzI B e L a hb hinner hy)
theorem z77 {x : cZ}
    (hx : bhX L * b < ‖x‖) :
    fr3 e L a ρ x ∈ B.closedBallᶜ := by
  have hlin := z78 L hb hρ
    (hsize.trans (by nlinarith)) hx
  have hmem : (ULift.up (a + cDH L ρ x) :
      aQM.{u}.carrier) ∈ e '' B.closedBallᶜ := by
    rw [qE3 B e L b hb a hinner]
    change b < ‖L.symm ((a + cDH L ρ x) - a)‖
    rwa [add_sub_cancel_left]
  obtain ⟨y, hy, heq⟩ := hmem
  change e.symm (ULift.up (a + cDH L ρ x)) ∈
    B.closedBallᶜ
  rw [← heq, e.symm_apply_apply]
  exact hy
theorem qE4 :
    Set.LeftInvOn (fr2 e L a ρ)
      (fr3 e L a ρ)
      {x : cZ | bhX L * b < ‖x‖} := by
  intro x hx
  change cDG L ρ
    ((e (e.symm (ULift.up (a + cDH L ρ x)))).down - a) = x
  rw [e.apply_symm_apply]
  simp only [ULift.down_up, add_sub_cancel_left]
  exact qE5 L hρ
    (norm_pos_iff.mp ((mul_pos (c4d L) hb).trans hx))
theorem qE6 :
    Set.LeftInvOn (fr3 e L a ρ)
      (fr2 e L a ρ)
      B.closedBallᶜ := by
  intro y hy
  have hne := mzJ L hb
    (mzI B e L a hb hinner hy)
  change e.symm (ULift.up (a + cDH L ρ
    (cDG L ρ ((e y).down - a)))) = y
  rw [z79 L hρ hne]
  have hpoint : (ULift.up (a + ((e y).down - a)) :
      aQM.{u}.carrier) = e y := by
    apply ULift.ext
    abel
  rw [hpoint, e.symm_apply_apply]
theorem qE7 :
    Qf (𝓡 3) (𝓡 3) ∞ (fr2 e L a ρ)
      B.closedBallᶜ := by
  have hc : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun y : aQM.{u}.carrier => (e y).down - a) :=
    ((dfG cZ).comp e.contMDiff).sub contMDiff_const
  have hJ : Qf (𝓡 3) (𝓡 3) ∞ (cDG L ρ)
      {x : cZ | b < ‖L.symm x‖} := by
    intro x hx
    exact (z8a L
      (mzJ L hb hx)).contMDiffAt.contMDiffWithinAt
  exact hJ.comp hc.contMDiffOn (fun y hy =>
    mzI B e L a hb hinner hy)
theorem qE8 :
    Qf (𝓡 3) (𝓡 3) ∞ (fr3 e L a ρ)
      {x : cZ | bhX L * b < ‖x‖} := by
  have hJ : Qf (𝓡 3) (𝓡 3) ∞ (cDH L ρ)
      {x : cZ | bhX L * b < ‖x‖} := by
    intro x hx
    exact (z8b L (norm_pos_iff.mp
      ((mul_pos (c4d L) hb).trans hx))).contMDiffAt.contMDiffWithinAt
  exact e.symm.contMDiff.comp_contMDiffOn
    ((dfF cZ).comp_contMDiffOn
      (contMDiff_const.contMDiffOn.add hJ))
noncomputable def z8c :
    ↥(B.closedBallᶜ) ≃ₜ {x : cZ | bhX L * b < ‖x‖} where
  toFun y := ⟨fr2 e L a ρ y.val,
    kag B e L a hb hρ hsize hinner y.property⟩
  invFun x := ⟨fr3 e L a ρ x.val,
    z77 B e L a hb hρ hsize hinner x.property⟩
  left_inv y := Subtype.ext (qE6 B e L a hb hρ hsize hinner y.property)
  right_inv x := Subtype.ext (qE4 B e L a hb hρ hsize hinner x.property)
  continuous_toFun :=
    (qE7 B e L a hb hρ hsize hinner).continuousOn.domRestrict.subtype_mk _
  continuous_invFun :=
    (qE8 B e L a hb hρ hsize hinner).continuousOn.domRestrict.subtype_mk _
noncomputable def fr4 : ae2 B.closedBallᶜ where
  homeomorph := (qE9 (mul_pos (c4d L) hb)).trans
    (z8c B e L a hb hρ hsize hinner).symm
  coordinate := fr3 e L a ρ ∘
    dHn (bhX L * b)
  aLn _ := rfl
  av5 :=
    (qE8 B e L a hb hρ hsize hinner).comp
      mzK
      (fun _ hz => iKx (mul_pos (c4d L) hb) hz)
  inverse := dHo (bhX L * b) ∘
    fr2 e L a ρ
  auh _ hy := mzL (mul_pos (c4d L) hb)
    (kag B e L a hb hρ hsize hinner hy)
  tA := by
    intro z hz
    change dHo (bhX L * b)
      (fr2 e L a ρ (fr3 e L a ρ
        (dHn (bhX L * b) z))) = z
    rw [qE4 B e L a hb hρ hsize hinner
      (iKx (mul_pos (c4d L) hb) hz)]
    exact mzM (mul_pos (c4d L) hb) hz
  z7 := by
    intro y hy
    change fr3 e L a ρ
      (dHn (bhX L * b)
        (dHo (bhX L * b)
          (fr2 e L a ρ y))) = y
    rw [mzN (mul_pos (c4d L) hb)
      (kag B e L a hb hρ hsize hinner hy)]
    exact qE6 B e L a hb hρ hsize hinner hy
  yF :=
    (mzO (mul_pos (c4d L) hb)).comp
      (qE7 B e L a hb hρ hsize hinner)
      (fun _ hy => kag B e L a hb hρ hsize hinner hy)
theorem z8d (z : e8) :
    (fr4 B e L a hb hρ hsize hinner).coordinate z =
      e.symm (ULift.up (a + cDH L ρ
        (dHn (bhX L * b) z))) := rfl
theorem qFa (y : aQM.{u}.carrier) :
    (fr4 B e L a hb hρ hsize hinner).inverse y =
      dHo (bhX L * b)
        (cDG L ρ ((e y).down - a)) := rfl
theorem qFb (z : aZ) {t : ℝ}
    (ht : 1 < t) (htop : t ≤ 5 / 4) :
    (fr4 B e L a hb hρ hsize hinner).inverse (B.map (t • z.val)) =
      (a4P L z, 1 - 1 / t) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hz : ‖t • z.val‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, show ‖z.val‖ = 1 by simp, mul_one]
  have hbound : ‖L ((b * t) • z.val)‖ ≤ (5 / 4) * ρ := by
    calc
      ‖L ((b * t) • z.val)‖ ≤
          ‖(L : cZ →L[ℝ] cZ)‖ * ‖(b * t) • z.val‖ :=
        (L : cZ →L[ℝ] cZ).le_opNorm _
      _ = (‖(L : cZ →L[ℝ] cZ)‖ * b) * t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hb ht0),
          show ‖z.val‖ = 1 by simp, mul_one]
        ring
      _ ≤ ρ * t := mul_le_mul_of_nonneg_right hsize ht0.le
      _ ≤ (5 / 4) * ρ := by nlinarith
  rw [qFa, hinner _ (hz.trans_le htop),
    add_sub_cancel_left, smul_smul,
    z8e L hρ z (mul_pos hb ht0) hbound]
  have hrad : bhX L * b < bhX L * (b * t) := by
    nlinarith [mul_pos (c4d L) hb]
  have h := z8f
    (mul_pos (c4d L) hb) (a4P L z) hrad
  change dHo (bhX L * b)
    ((bhX L * (b * t)) • (a4P L z).val) =
      (a4P L z, 1 - 1 / t)
  change dHo (bhX L * b)
    ((bhX L * (b * t)) • (a4P L z).val) =
      (a4P L z, 1 - (bhX L * b) /
        (bhX L * (b * t))) at h
  rw [h]
  congr 2
  field_simp [hb.ne', ht0.ne', (c4d L).ne'] <;> ring
theorem z8g (z : aZ) {t : ℝ}
    (ht : 1 < t) (htop : t ≤ 5 / 4) :
    (fr4 B e L a hb hρ hsize hinner).coordinate
      (a4P L z, 1 - 1 / t) = B.map (t • z.val) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hz : ‖t • z.val‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, show ‖z.val‖ = 1 by simp, mul_one]
  have hmem : B.map (t • z.val) ∈ B.closedBallᶜ := by
    rintro ⟨x, hx, heq⟩
    have hx2 : x ∈ Metric.ball (0 : cZ) 2 :=
      (Metric.closedBall_subset_ball (by norm_num)) hx
    have ht2 : t • z.val ∈ Metric.ball (0 : cZ) 2 := by
      simp only [Metric.mem_ball, dist_zero_right, hz]
      linarith
    have heq' : x = t • z.val := B.tA.injOn hx2 ht2 heq
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    rw [heq', hz] at hxnorm
    exact (not_le.mpr ht) hxnorm
  rw [← qFb B e L a hb hρ hsize hinner z ht htop]
  exact (fr4 B e L a hb hρ hsize hinner).z7 hmem
theorem z8h (y : aQM.{u}.carrier)
    (hfix : e y = y) (hy : (3 / 2) * ρ ≤ ‖y.down - a‖) :
    (fr4 B e L a hb hρ hsize hinner).inverse y =
      (aAq (y.down - a),
        1 - (bhX L * b) / ‖y.down - a‖) := by
  rw [qFa, hfix, z8i L hρ hy]
  rfl
theorem z8j (z : aZ) (s : ℝ)
    (hfix : e (ULift.up (a +
      (bhX L * b / (1 - s)) • z.val)) =
        ULift.up (a + (bhX L * b / (1 - s)) • z.val))
    (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (acH : (3 / 2) * ρ ≤ bhX L * b / (1 - s)) :
    (fr4 B e L a hb hρ hsize hinner).coordinate (z, s) =
      ULift.up (a + (bhX L * b / (1 - s)) • z.val) := by
  have hnorm := mzP (mul_pos (c4d L) hb)
    (show (z, s) ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 from ⟨Set.mem_univ _, hs⟩)
  rw [z8d, z8k L hρ (hnorm.symm ▸ acH)]
  change e.symm (ULift.up (a +
    (bhX L * b / (1 - s)) • z.val)) = _
  simpa only [e.symm_apply_apply] using (congrArg (fun y => e.symm y) hfix).symm
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier]
theorem qJT (x : (F.event T hT).terminal.carrier) :
    (F.event T hT).aaA.inverse x ∈ (F.event T hT).aBF := by
  exact (F.event T hT).aaA.axZ.subset
    (Set.mem_image_of_mem _ (Set.mem_univ x))
def aahc :
    (F.event T hT).terminal.carrier ≃ₜ (F.event T hT).aBF where
  toFun := fun x => ⟨(F.event T hT).aaA.inverse x,
    qJT F T hT x⟩
  invFun := fun x => (F.event T hT).aaA.map x.1
  left_inv := fun x => (F.event T hT).aaA.z7 (Set.mem_univ x)
  right_inv := fun x => Subtype.ext ((F.event T hT).aaA.tA x.2)
  continuous_toFun := (qJU F T hT).subtype_mk _
  continuous_invFun := (F.event T hT).aaA.agA.continuousOn.domRestrict
theorem qJV :
    Topology.IsOpenEmbedding (F.event T hT).aaA.inverse :=
  (F.event T hT).aBF_open.isOpenEmbedding_subtypeVal.comp
    (aahc F T hT).isOpenEmbedding
def efP (i : Fin (F.event T hT).w6) :
    e8 → (F.slice (F.event T hT).kQ).carrier :=
  (F.event T hT).aaA.inverse ∘ ((F.event T hT).vP i).b9.cO
theorem aahd (i : Fin (F.event T hT).w6) :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (efP F T hT i)
      (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :=
  (contMDiffOn_univ.mp (F.event T hT).aaA.yF).comp_contMDiffOn
    (((F.event T hT).vP i).b9.acz.mono (kbl _))
theorem qJW (i : Fin (F.event T hT).w6)
    {U : Set e8} (hU : IsOpen U)
    (hsub : U ⊆ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) :
    IsOpen (efP F T hT i '' U) := by
  change IsOpen (((F.event T hT).aaA.inverse ∘
    ((F.event T hT).vP i).b9.cO) '' U)
  rw [Set.image_comp]
  exact (qJV F T hT).isOpenMap _
    (aahe _ hU (hsub.trans (kbl _)))
theorem qJX (i : Fin (F.event T hT).w6) :
    efP F T hT i '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      (F.event T hT).aaA.inverse ''
        ((F.event T hT).vP i).b9.lK := by
  change ((F.event T hT).aaA.inverse ∘
    ((F.event T hT).vP i).b9.cO) '' _ = _
  rw [Set.image_comp, ← ((F.event T hT).vP i).b9.amF]
theorem aahf (i : Fin (F.event T hT).w6) :
    efP F T hT i '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) ⊆
      interior (F.event T hT).acu := by
  have hsub : (Set.univ : Set aZ) ×ˢ Set.Ioo (-1 : ℝ) 0 ⊆
      Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans zero_lt_one⟩
  have hopen := qJW F T hT i (isOpen_univ.prod isOpen_Ioo) hsub
  apply hopen.subset_interior_iff.mpr
  rintro x ⟨z, hz, rfl⟩
  have hdomain := kbl ((F.event T hT).vP i).b9 (hsub hz)
  have wD : ((F.event T hT).vP i).b9.cO z ∈
      ((F.event T hT).vP i).b9.region (-((F.event T hT).vP i).b9.epsilon⁻¹) 0 := by
    refine ⟨b6y _ hdomain, ?_, ?_⟩
    · rw [iLe _ hdomain]
      exact hdomain.2.1
    · rw [iLe _ hdomain]
      exact hz.2.2
  obtain ⟨y, hy, heq⟩ := (F.event T hT).cSM i wD
  change (F.event T hT).aaA.inverse
    (((F.event T hT).vP i).b9.cO z) ∈ (F.event T hT).acu
  rw [← heq, (F.event T hT).aaA.tA
    ((F.event T hT).bjp hy)]
  exact hy
theorem aahg (i : Fin (F.event T hT).w6) :
    Disjoint (efP F T hT i '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1))
      (F.event T hT).acu := by
  apply Set.disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ ana
  have hdomain := kbl ((F.event T hT).vP i).b9
    ⟨hz.1, (neg_one_lt_zero.trans hz.2.1), hz.2.2⟩
  have wD : ((F.event T hT).vP i).b9.cO z ∈
      ((F.event T hT).vP i).b9.region 0 ((F.event T hT).vP i).b9.epsilon⁻¹ := by
    refine ⟨b6y _ hdomain, ?_, ?_⟩
    · rw [iLe _ hdomain]
      exact hz.2.1
    · rw [iLe _ hdomain]
      exact hdomain.2.2
  have hmem : ((F.event T hT).vP i).b9.cO z ∈
      (F.event T hT).aaA.map '' (F.event T hT).acu :=
    ⟨efP F T hT i z, ana,
      (F.event T hT).aaA.z7 (Set.mem_univ _)⟩
  exact Set.disjoint_left.mp ((F.event T hT).dD1 i) wD hmem
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
variable {M : Type u} [Qc M]
  [ChartedSpace (Qb ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem qHz (N : d9 g) (a b : ℝ) : IsOpen (N.region a b) := by
  have heq : N.region a b = N.carrier ∩
      N.dD ⁻¹' (Set.univ ×ˢ Set.Ioo a b) := by
    ext x
    simp [d9.region, and_assoc, and_left_comm, and_comm]
  rw [heq]
  exact N.afX.continuousOn.isOpen_inter_preimage
    N.rO (isOpen_univ.prod isOpen_Ioo)
theorem qHA (N : d9 g) :
    N.lK ⊆ N.region (-N.epsilon⁻¹) 1 := by
  intro x hx
  have o7 := N.abQ hx
  rw [N.amF] at hx
  obtain ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩ := hx
  have hs0 : s = 0 := hs
  subst s
  have hdomain : (z, (0 : ℝ)) ∈ Set.univ ×ˢ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    qHB N ⟨Set.mem_univ z, Set.mem_singleton (0 : ℝ)⟩
  refine ⟨o7, ?_, ?_⟩ <;> rw [iLe N hdomain]
  · exact neg_neg_of_pos (inv_pos.mpr N.epsilon_pos)
  · exact zero_lt_one
variable {g₀ : k5} {K : agd}
  {I : aPV K g} (R : aCQ g₀ I)
theorem qHC :
    IsOpen (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) :=
  iKK (qHz I.b9 _ _)
    R.cCe R.eb3 R.b6U
    (qHz I.b9 _ _) Set.Subset.rfl
theorem mAX {y : R.output.carrier}
    (hy : y ∈ R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) :
    R.bm5 y ∈ I.b9.region (-I.b9.epsilon⁻¹) 1 := by
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [R.b6U hx]
theorem mAY {U : Set cZ} (hU : IsOpen U)
    (hsub : U ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    IsOpen (R.at6 '' U) :=
  iKK (kaP _ _) R.c2I
    R.cHO R.dqo hU hsub
theorem qHD {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    closure (R.at6 '' Metric.ball 0 r) = R.at6 '' Metric.closedBall 0 r := by
  have hc : ContinuousOn R.at6 (closure (Metric.ball (0 : cZ) r)) := by
    rw [closure_ball _ hr.ne']
    exact R.c2I.continuousOn.mono hsub
  apply (closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
    ((isCompact_closedBall (0 : cZ) r).image_of_continuousOn
      (R.c2I.continuousOn.mono hsub)).isClosed).antisymm
  simpa only [closure_ball _ hr.ne'] using hc.image_closure
theorem aacA {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    frontier (R.at6 '' Metric.ball 0 r) = R.at6 '' Metric.sphere 0 r := by
  rw [(mAY R Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans hsub)).frontier_eq,
    qHD R hr hsub]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hout⟩
    refine ⟨x, ?_, rfl⟩
    have hn : x ∉ Metric.ball (0 : cZ) r := fun h =>
      hout (Set.mem_image_of_mem R.at6 h)
    exact le_antisymm hx (le_of_not_gt hn)
  · rintro ⟨x, hx, rfl⟩
    have bty : x ∈ Metric.closedBall (0 : cZ) r := hx.le
    refine ⟨Set.mem_image_of_mem R.at6 bty, ?_⟩
    rintro ⟨z, hz, heq⟩
    have hzx := R.dqo.injOn (hsub (Metric.ball_subset_closedBall hz))
      (hsub bty) heq
    subst z
    exact (ne_of_lt hz) hx
theorem qHE {r : ℝ} (hr : 0 < r)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r)
    (hsub : Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    R.at6 '' Metric.sphere 0 r = R.collapse '' I.b9.lK := by
  rw [R.bTK, hball, aacA R hr hsub]
theorem qHF {r : ℝ} (hr : 0 < r)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r)
    (hsub : Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    IsOpen (g₀.metric.ball 0 (g₀.s9.radius + 5) ∩
      R.at6 ⁻¹' (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1)) ∧
    Metric.sphere 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5) ∩
      R.at6 ⁻¹' (R.collapse '' I.b9.region (-I.b9.epsilon⁻¹) 1) := by
  refine ⟨R.c2I.continuousOn.isOpen_inter_preimage
    (kaP _ _) (qHC R), ?_⟩
  intro x hx
  refine ⟨hsub hx.le, ?_⟩
  apply Set.image_mono (qHA I.b9)
  rw [← qHE R hr hball hsub]
  exact Set.mem_image_of_mem R.at6 hx
theorem aacB {r : ℝ} (hr : 0 < r)
    (hball : g₀.metric.ball 0 (g₀.s9.radius + 4) = Metric.ball 0 r)
    (hsub : Metric.closedBall 0 r ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5))
    {x : cZ} (hx : x ∈ g₀.metric.ball 0 (g₀.s9.radius + 5))
    (hout : x ∉ Metric.closedBall (0 : cZ) r) :
    R.bm5 (R.at6 x) ∈ I.b9.region (-I.b9.epsilon⁻¹) 0 ∧
      R.collapse (R.bm5 (R.at6 x)) = R.at6 x := by
  have hy : R.at6 x ∈ (closure (R.at6 ''
      g₀.metric.ball 0 (g₀.s9.radius + 4)))ᶜ := by
    rw [hball, qHD R hr hsub]
    rintro ⟨z, hz, heq⟩
    exact hout ((R.dqo.injOn (hsub hz) hx heq) ▸ hz)
  rw [R.dqp] at hy
  obtain ⟨q, hq, heq⟩ := hy
  have gOt : q ∈ I.b9.region (-I.b9.epsilon⁻¹) 1 :=
    ⟨hq.1, hq.2.1, hq.2.2.trans zero_lt_one⟩
  have hinv : R.bm5 (R.at6 x) = q := by
    rw [← heq, R.b6U gOt]
  exact ⟨hinv ▸ hq, by rw [hinv]; exact heq⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (phi : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
attribute [local instance] eBj fsq
  iLQ mCo
noncomputable def cUT (z : e8) :
    (bwE.{u} phi).carrier :=
  ULift.up (bUG phi z)
def cUS : Set (bwE.{u} phi).carrier :=
  ULift.down ⁻¹' fsr phi
theorem qKR :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (cUT.{u} phi) :=
  (qKH phi).comp (kbz phi).contMDiff
noncomputable def mBV (a : ℝ) (oT : 2 * a ≤ 1) :
    PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8
      (bwE.{u} phi).carrier ∞ where
  toFun := cUT phi
  invFun q := eBk phi (-a) a q.down
  source := Set.univ ×ˢ Set.Ioo (-a) a
  target := ULift.down ⁻¹' (bUG phi '' (Set.univ ×ˢ Set.Ioo (-a) a))
  map_source' := fun _ hz => Set.mem_image_of_mem _ hz
  map_target' := fun {_} hq => kbA phi (-a) a hq
  left_inv' := mCv phi (-a) a (by linarith)
  right_inv' := fun _ hq => ULift.ext _ _ (kbB phi (-a) a hq)
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := ((aajL phi (-a) a (by linarith)).open_target).preimage
    continuous_uliftDown
  contMDiffOn_toFun := (qKR phi).contMDiffOn
  contMDiffOn_invFun := (mCw phi (-a) a (by linarith)).comp
    (kbt phi).contMDiffOn (fun _ hq => hq)
theorem qJG (a : ℝ) (oT : 2 * a ≤ 1) :
    brF (mBV.{u} phi a oT) =
      cUS phi := by
  change cUT phi '' (Set.univ ×ˢ ({0} : Set ℝ)) = _
  ext q
  constructor
  · rintro ⟨z, hz, hq⟩
    change q.down ∈ fsr phi
    rw [← qKF]
    refine ⟨z.1, ?_⟩
    have hz0 : z.2 = 0 := hz.2
    have hdown := congrArg ULift.down hq
    change bUG phi (z.1, z.2) = q.down at hdown
    simpa only [hz0] using hdown
  · intro hq
    change q.down ∈ fsr phi at hq
    rw [← qKF] at hq
    obtain ⟨z, hz⟩ := hq
    exact ⟨(z, 0), ⟨Set.mem_univ _, rfl⟩, ULift.ext _ _ hz⟩
theorem aajM :
    cUT.{u} phi '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) =
      (cUS phi)ᶜ := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    change bUG phi z ∈ (fsr phi)ᶜ
    rw [← iLP]
    exact ⟨z, hz, rfl⟩
  · intro hq
    change q.down ∈ (fsr phi)ᶜ at hq
    rw [← iLP] at hq
    obtain ⟨z, hz, heq⟩ := hq
    exact ⟨z, hz, ULift.ext _ _ heq⟩
theorem mCx (q : (bwE.{u} phi).carrier)
    (hq : q ∈ (cUS phi)ᶜ) :
    eBk phi 0 1 q.down ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1 := by
  apply kbA phi 0 1
  rw [iLP]
  exact hq
noncomputable def aadd
    {A : l5.{u}} {U : Set A.carrier} (C : ae2 U) :
    ak4 A (bwE.{u} phi) U
      (cUS phi)ᶜ := by
  let f : A.carrier → (bwE phi).carrier :=
    fun x => cUT phi (C.inverse x)
  let g : (bwE phi).carrier → A.carrier :=
    fun y => C.coordinate (eBk phi 0 1 y.down)
  have hfmem : Set.MapsTo f U (cUS phi)ᶜ := by
    intro x hx
    rw [← aajM]
    exact ⟨C.inverse x, C.auh x hx, rfl⟩
  have hgmem : Set.MapsTo g (cUS phi)ᶜ U :=
    fun y hy => iKp C (mCx phi y hy)
  have hleft : Set.LeftInvOn g f U := by
    intro x hx
    change C.coordinate (eBk phi 0 1
      (bUG phi (C.inverse x))) = x
    rw [mCv phi 0 1 (by norm_num) (C.auh x hx),
      C.z7 hx]
  have hright : Set.LeftInvOn f g (cUS phi)ᶜ := by
    intro y hy
    apply ULift.ext
    change bUG phi (C.inverse
      (C.coordinate (eBk phi 0 1 y.down))) = y.down
    rw [C.tA (mCx phi y hy)]
    apply kbB phi 0 1
    rw [iLP]
    exact hy
  exact {
    map := f
    inverse := g
    aoi := Set.Subset.antisymm (Set.image_subset_iff.mpr hfmem)
      (fun y hy => ⟨g y, hgmem hy, hright hy⟩)
    axZ := Set.Subset.antisymm (Set.image_subset_iff.mpr hgmem)
      (fun x hx => ⟨f x, hfmem hx, hleft hx⟩)
    tA := hleft
    z7 := hright
    agA := (qKR phi).comp_contMDiffOn C.yF
    yF := C.av5.comp
      ((mCw phi 0 1 (by norm_num)).comp
        (kbt phi).contMDiffOn (fun y hy => by
          rw [iLP]
          exact hy))
      (fun y hy => mCx phi y hy) }
end PoincareMT.M38
end
section
open Set Topology Metric
namespace PoincareMT.M38
theorem aad2 (U : Set vG) :
    (Quotient.mk' : vG → akp) ⁻¹'
      ((Quotient.mk' : vG → akp) '' U) =
        U ∪ (Neg.neg ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨y, hy, heq⟩
    rcases (Quotient.exact heq : y = x ∨ y = -x) with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (hx | hx)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨-x, hx, Quotient.sound (Or.inr rfl)⟩
theorem iLn :
    IsOpenQuotientMap (Quotient.mk' : vG → akp) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  rw [aad2]
  exact hU.union (hU.preimage continuous_neg)
theorem gQb : T2Space akp := by
  apply (t2Space_iff_of_isOpenQuotientMap iLn).mpr
  have heq : {z : vG × vG |
      (Quotient.mk' z.1 : akp) = Quotient.mk' z.2} =
      {z | z.1 = z.2} ∪ {z | z.1 = -z.2} := by
    ext z
    exact Quotient.eq
  rw [heq]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (continuous_neg.comp continuous_snd))
theorem mBc (a : vG) : -a ≠ a := by
  intro h
  have ha : (a : Qb ℝ (Fin 4)) = 0 := by
    ext i
    have hi := congrArg (fun z : vG => (z : Qb ℝ (Fin 4)) i) h
    change -(a.val i) = a.val i at hi
    change a.val i = 0
    linarith
  exact ne_zero_of_mem_unit_sphere a ha
theorem qIs (a : vG) :
    IsConnected {x : vG | x ≠ a ∧ x ≠ -a} := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let e := stereographic' 3 a
  have hneg : -a ∈ e.source := by
    simpa only [e, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff]
      using mBc a
  have hsource (x : vG) (hx : x ≠ a) : x ∈ e.source := by
    simpa only [e, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using hx
  have htarget (z : Qb ℝ (Fin 3)) : z ∈ e.target := by
    simp only [e, stereographic'_target, Set.mem_univ]
  have hcont : Continuous e.symm := by
    apply continuousOn_univ.mp
    simpa only [OpenPartialHomeomorph.symm_source, e, stereographic'_target]
      using e.symm.continuousOn
  have himage : e.symm '' ({e (-a)}ᶜ : Set (Qb ℝ (Fin 3))) =
      {x : vG | x ≠ a ∧ x ≠ -a} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have bWP := e.map_target (htarget z)
      refine ⟨?_, ?_⟩
      · simpa only [e, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff]
          using bWP
      · intro heq
        exact hz ((e.right_inv (htarget z)).symm.trans (congrArg e heq))
    · intro hx
      refine ⟨e x, ?_, e.left_inv (hsource x hx.1)⟩
      intro heq
      exact hx.2 (e.injOn (hsource x hx.1) hneg heq)
  rw [← himage]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) (e (-a))).image e.symm hcont.continuousOn
theorem qIt (a : vG) :
    (Quotient.mk' : vG → akp) ⁻¹'
      {q | q ≠ Quotient.mk' a} = {x | x ≠ a ∧ x ≠ -a} := by
  ext x
  change (¬ (Quotient.mk' x : akp) = Quotient.mk' a) ↔ _
  constructor
  · intro h
    exact ⟨fun hx => h (congrArg Quotient.mk' hx),
      fun hx => h (Quotient.sound (Or.inr hx))⟩
  · rintro ⟨h₁, h₂⟩ h
    exact (Quotient.exact h : x = a ∨ x = -a).elim h₁ h₂
theorem mBd (p : akp) :
    IsConnected {q : akp | q ≠ p} := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
  have hpre : IsConnected
      ((Quotient.mk' : vG → akp) ⁻¹'
        {q | q ≠ Quotient.mk' a}) := by
    rw [qIt]
    exact qIs a
  have himage := hpre.image (Quotient.mk' : vG → akp)
    continuous_quotient_mk'.continuousOn
  rw [Set.image_preimage_eq _ iLn.surjective] at himage
  exact himage
theorem aad3 (p : akp) :
    ¬ Qe {q : akp | q ≠ p} := by
  let : T2Space akp := gQb
  let : ConnectedSpace vG :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
  intro hcompact
  have hclosed : IsClosed {x : vG | x ≠ a ∧ x ≠ -a} := by
    rw [← qIt]
    exact hcompact.isClosed.preimage continuous_quotient_mk'
  have hopen : IsOpen {x : vG | x ≠ a ∧ x ≠ -a} :=
    (isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)
  have heq := (IsClopen.eq_univ ⟨hclosed, hopen⟩
    (qIs a).nonempty)
  have ha : a ∈ {x : vG | x ≠ a ∧ x ≠ -a} :=
    heq.symm ▸ Set.mem_univ a
  exact ha.1 rfl
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.M38
theorem aadc (Q : l5)
    [CompactSpace Q.carrier] (B : aYj Q) :
    let A := c4g Q B.projection B.a12
    let h := fr8 Q B.projection B.a12
    ∃ Φ : ℝ → A.carrier → A.carrier,
      (∀ a, Φ 0 a = a) ∧
      (∀ s t a, Φ (s + t) a = Φ s (Φ t a)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (Function.uncurry Φ) ∧
      ∀ t a, h (Φ t a) = h a + t := by
  let A := c4g Q B.projection B.a12
  let h := fr8 Q B.projection B.a12
  have hs := mAf Q B.projection B.a12
  obtain ⟨X, hX, lB⟩ := z88 A h hs
    (aac7 Q B)
  obtain ⟨Φ, hi, _, ha, hΦ, hh⟩ :=
    Poincare.Manifold.soL hs
      (a03.qFB B.projection B.cSw) hX lB
  exact ⟨Φ, hi, ha, hΦ, hh⟩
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
noncomputable def dHv (p : aqG.{u}.carrier)
    (r : ℝ) (hr : 0 < r) : ahm aqG.{u} := by
  let q : aqG.{u}.carrier := ULift.up (-p.down)
  let f : cZ → aqG.{u}.carrier :=
    fun x => b2W q (ULift.up (r • x))
  let g : aqG.{u}.carrier → cZ :=
    fun y => r⁻¹ • (cDM q y).down
  have jg : ContDiff ℝ ∞ (fun x : cZ => r • x) :=
    contDiff_const_smul r
  have aacP : ContDiff ℝ ∞ (fun x : cZ => r⁻¹ • x) :=
    contDiff_const_smul r⁻¹
  have hup : ContMDiff (𝓡 3) (𝓡 3) ∞
      (fun x : cZ => (ULift.up (r • x) : aQM.{u}.carrier)) :=
    (dfF cZ).comp
      jg.contMDiff
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := (mAD q).comp hup
  have hsub : f '' Metric.ball 0 2 ⊆ ({q} : Set aqG.{u}.carrier)ᶜ := by
    rintro _ ⟨x, _, rfl⟩
    exact fse q (ULift.up (r • x))
  have hg : Qf (𝓡 3) (𝓡 3) ∞ g (f '' Metric.ball 0 2) :=
    aacP.contMDiff.comp_contMDiffOn
      ((dfG cZ).comp_contMDiffOn
        ((mAE q).mono hsub))
  have hleft : Set.LeftInvOn g f (Metric.ball (0 : cZ) 2) := by
    intro x _
    change r⁻¹ • (cDM q (b2W q (ULift.up (r • x)))).down = x
    rw [eZL q (Set.mem_univ _)]
    change r⁻¹ • (r • x) = x
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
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
theorem mA3 (p : aqG.{u}.carrier) {r : ℝ} (hr : 0 < r)
    (x : cZ) :
    (dHv p r hr).map x =
      b2W (ULift.up (-p.down)) (ULift.up (r • x)) := rfl
theorem qHN (p y : aqG.{u}.carrier)
    {r : ℝ} (hr : 0 < r) :
    (dHv p r hr).inverse y =
      r⁻¹ • (cDM (ULift.up (-p.down)) y).down := rfl
theorem kaD (p : aqG.{u}.carrier) :
    b2W p (ULift.up 0) = ULift.up (-p.down) := by
  apply ULift.ext
  change blF p.down 0 = -p.down
  simpa only [neg_neg] using mA4 (-p.down)
theorem aacQ (p : aqG.{u}.carrier)
    {r : ℝ} (hr : 0 < r) : (dHv p r hr).map 0 = p := by
  rw [mA3, smul_zero, kaD]
  apply ULift.ext
  exact neg_neg p.down
theorem aacR (p y : aqG.{u}.carrier)
    {r : ℝ} (hr : 0 < r) (hy : y ≠ ULift.up (-p.down)) :
    (dHv p r hr).map ((dHv p r hr).inverse y) = y := by
  rw [mA3, qHN, smul_smul,
    mul_inv_cancel₀ hr.ne', one_smul]
  exact gPW (ULift.up (-p.down)) hy
theorem kaE (p y : aqG.{u}.carrier)
    {r : ℝ} (hr : 0 < r) :
    y ∈ (dHv p r hr).closedBall ↔
      y ≠ ULift.up (-p.down) ∧ ‖(cDM (ULift.up (-p.down)) y).down‖ ≤ r := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mA3]
    refine ⟨fse _ _, ?_⟩
    rw [eZL _ (Set.mem_univ _)]
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change ‖r • x‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  · rintro ⟨hy, hnorm⟩
    refine ⟨(dHv p r hr).inverse y, ?_,
      aacR p y hr hy⟩
    rw [Metric.mem_closedBall, dist_zero_right, qHN,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * ‖(cDM (ULift.up (-p.down)) y).down‖ ≤ r⁻¹ * r :=
        mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hr).le
      _ = 1 := inv_mul_cancel₀ hr.ne'
theorem aacS (p : aqG.{u}.carrier)
    (x : cZ) (hx : x ≠ 0) :
    ‖(cDM (ULift.up (-p.down)) (b2W p (ULift.up x))).down‖ =
      4 / ‖x‖ := by
  have h := qHO (-p.down) x hx
  simp only [neg_neg] at h
  change ‖stereographic' 3 (-p.down) (blF p.down x)‖ = _
  rw [blF, h, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))),
    (cUN (-p.down)).norm_map]
  field_simp [norm_ne_zero_iff.mpr hx]
theorem qHP (p : aqG.{u}.carrier)
    {r : ℝ} (hr : 0 < r) (x : cZ) :
    b2W p (ULift.up x) ∈ (dHv p r hr).closedBall ↔
      4 / r ≤ ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    rw [kaD, kaE]
    simp only [ne_eq, not_true_eq_false, false_and, norm_zero, false_iff]
    exact not_le.mpr (div_pos (by norm_num) hr)
  · have hne : b2W p (ULift.up x) ≠ ULift.up (-p.down) := by
      intro heq
      have hzero := kaD p
      have hinj := (eZL p).injOn
        (Set.mem_univ (ULift.up x)) (Set.mem_univ (ULift.up 0)) (heq.trans hzero.symm)
      exact hx (congrArg ULift.down hinj)
    rw [kaE, and_iff_right hne,
      aacS p x hx]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [div_le_iff₀ hn, div_le_iff₀ hr]
    exact by rw [mul_comm]
theorem qGY (p : aqG.{u}.carrier)
    {r : ℝ} (hr : 0 < r) :
    (dHv p r hr).closedBallᶜ =
      (fun x : cZ => b2W p (ULift.up x)) ''
        Metric.ball 0 (4 / r) := by
  ext y
  constructor
  · intro hy
    have hyp : y ≠ p := by
      intro heq
      apply hy
      refine ⟨0, by simp, ?_⟩
      rw [aacQ, heq]
    let x := (cDM p y).down
    have hxy : b2W p (ULift.up x) = y := gPW p hyp
    refine ⟨x, ?_, hxy⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_not_ge (fun h => hy (hxy ▸ (qHP p hr x).mpr h))
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_compl_iff, qHP]
    exact not_le.mpr (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (Qb ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
  {N : aPs (M := M)}
def iKa (I : bf9 N) (L : bGE I)
    (j : f2C I L) : l5.{u} :=
  (a13 I L j.1).conclusion.piece j.2.1
def efz (I : bf9 N) (L : bGE I)
    (e : bpg I L) :=
  {j : f2C I L // e.1 ≤ j.1.1}
def f4C (I : bf9 N) (L : bGE I)
    (e : bpg I L) (j : efz I L e) :
    l5.{u} :=
  iKa I L j.1
theorem z4A (I : bf9 N)
    (L : bGE I) (j : f2C I L) :
    Nonempty (iKa I L j).carrier :=
  (a13 I L j.1).conclusion.dGD j.2.1 |>.nonempty.to_subtype
    |>.map Subtype.val
theorem iKc (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (heH : e.1 = I.b2J.bWV)
    (i : Fin (a13 I L e).conclusion.a4D) :
    (a13 I L e).conclusion.kind i ≠ .awG := by
  apply (a13 I L e).j43
  rw [heH]
  exact I.b2J.ljV
noncomputable def qC4 (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (heH : e.1 = I.b2J.bWV) :
    Fin (a13 I L e).conclusion.a4D ≃ efz I L e := by
  let f : Fin (a13 I L e).conclusion.a4D →
      efz I L e :=
    fun i => ⟨⟨e, ⟨i, iKc I L e heH i⟩⟩, le_rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have h : (⟨e, ⟨i, iKc I L e heH i⟩⟩ : f2C I L) =
        ⟨e, ⟨j, iKc I L e heH j⟩⟩ :=
      congrArg Subtype.val hij
    have h' : (⟨i, iKc I L e heH i⟩ : fqB I L e) =
        ⟨j, iKc I L e heH j⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg Subtype.val h'
  · rintro ⟨⟨s, i⟩, hs⟩
    have hse : s = e := by
      apply Subtype.ext
      apply le_antisymm
      · rw [heH]
        exact f2B I L s
      · exact hs
    subst s
    exact ⟨i.1, rfl⟩
theorem z4w (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (heH : e.1 = I.b2J.bWV)
    (i : Fin (a13 I L e).conclusion.a4D) :
    f4C I L e (qC4 I L e heH i) =
      (a13 I L e).conclusion.piece i := rfl
noncomputable def qC7 (I : bf9 N)
    (L : bGE I) (e e' : bpg I L)
    (horder : e.1 < e'.1)
    (aFM : ∀ s : ℝ, e.1 < s → s ∈ I.global.certificate.flow.lG →
      e'.1 ≤ s) :
    (efz I L e' ⊕ fqB I L e) ≃
      efz I L e := by
  let f : (efz I L e' ⊕ fqB I L e) →
      efz I L e :=
    Sum.elim (fun j => ⟨j.1, horder.le.trans j.2⟩) (fun j => ⟨⟨e, j⟩, le_rfl⟩)
  apply Equiv.ofBijective f
  constructor
  · intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        apply congrArg Sum.inl
        apply Subtype.ext
        exact congrArg (fun t : efz I L e => t.1) hxy
      | inr b =>
        have h : a.1.1.1 = e.1 := congrArg (fun j => j.1.1.1) hxy
        exact (not_lt_of_ge (h ▸ a.2) horder).elim
    | inr a =>
      cases y with
      | inl b =>
        have h : e.1 = b.1.1.1 := congrArg (fun j => j.1.1.1) hxy
        exact (not_lt_of_ge (h.symm ▸ b.2) horder).elim
      | inr b =>
        apply congrArg Sum.inr
        have h : (⟨e, a⟩ : f2C I L) = ⟨e, b⟩ :=
          congrArg Subtype.val hxy
        simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  · rintro ⟨⟨s, i⟩, hs⟩
    by_cases hse : s = e
    · subst s
      exact ⟨Sum.inr i, rfl⟩
    · have hes : e.1 < s.1 := lt_of_le_of_ne hs (fun h => hse (Subtype.ext h.symm))
      have iev : e'.1 ≤ s.1 := aFM s.1 hes (eX8 I L s)
      exact ⟨Sum.inl ⟨⟨s, i⟩, iev⟩, rfl⟩
theorem z4B (I : bf9 N)
    (L : bGE I) (e e' : bpg I L)
    (horder : e.1 < e'.1)
    (aFM : ∀ s : ℝ, e.1 < s → s ∈ I.global.certificate.flow.lG →
      e'.1 ≤ s)
    (j : efz I L e' ⊕ fqB I L e) :
    f4C I L e (qC7 I L e e' horder aFM j) =
      Sum.elim (f4C I L e')
        (fun i : fqB I L e =>
          (a13 I L e).conclusion.piece i.1) j := by
  cases j <;> rfl
def qC8 (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (fO : ∀ e' : bpg I L, e.1 ≤ e'.1) :
    efz I L e ≃ f2C I L :=
  Equiv.subtypeUnivEquiv fun j => fO j.1
theorem z4C (I : bf9 N)
    (L : bGE I) (e : bpg I L)
    (fO : ∀ e' : bpg I L, e.1 ≤ e'.1)
    (j : efz I L e) :
    iKa I L (qC8 I L e fO j) =
      f4C I L e j := rfl
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
open Topology
universe u
namespace PoincareMT
namespace ahm
variable {A : l5.{u}}
noncomputable def sumInl (B : ahm A) (Z : l5.{u}) :
    ahm (A.sum Z) where
  map := Sum.inl ∘ B.map
  inverse := Sum.elim B.inverse (fun _ => 0)
  agA := ContMDiff.inl.comp_contMDiffOn B.agA
  yF := by
    rw [Set.image_comp]
    exact j9t _ B.yF
  tA := by
    intro x hx
    exact B.tA hx
  z7 := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sum.inl (B.z7 (Set.mem_image_of_mem _ hx))
  open_embedding := IsOpenEmbedding.inl.comp B.open_embedding
@[simp] theorem j9u (B : ahm A)
    (Z : l5.{u}) :
    (B.sumInl Z).closedBall = Sum.inl '' B.closedBall := by
  exact Set.image_comp Sum.inl B.map (Metric.closedBall 0 1)
theorem iKe (B : ahm A) : IsClosed B.closedBall :=
  ((isCompact_closedBall (0 : cZ) 1).image_of_continuousOn
    (B.agA.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))).isClosed
end ahm
theorem j9v {A Z : l5.{u}} (U : Set A.carrier) :
    (Sum.inl '' U : Set (A.sum Z).carrier)ᶜ =
      (Sum.inl '' Uᶜ) ∪ Set.range Sum.inr := by
  ext x
  cases x <;> simp
noncomputable def a66.sumRight
    {A B C : l5.{u}}
    (S : a66 A B C) (Z : l5.{u}) :
    a66 A (B.sum Z) (C.sum Z) where
  aP1 := S.aP1
  aYi := S.aYi.sumInl Z
  ayh := Sum.inl '' S.ayh
  aGn := (Sum.inl '' S.aGn) ∪ Set.range Sum.inr
  bC6 := isOpenMap_inl _ S.bC6
  bAM := (isOpenMap_inl _ S.bAM).union isOpen_range_inr
  bet := S.bet.sumInl Z (S.aP1.map 0)
  bbe := {
    S.bbe.sumRight Z S.aYi.iKe.isOpen_compl S.bAM with
    aoi := by
      rw [ahm.j9u, j9v]
      exact (S.bbe.sumRight Z
        S.aYi.iKe.isOpen_compl S.bAM).aoi
    axZ := by
      rw [ahm.j9u, j9v]
      exact (S.bbe.sumRight Z
        S.aYi.iKe.isOpen_compl S.bAM).axZ
    tA := by
      rw [ahm.j9u, j9v]
      exact (S.bbe.sumRight Z
        S.aYi.iKe.isOpen_compl S.bAM).tA
    agA := by
      rw [ahm.j9u, j9v]
      exact (S.bbe.sumRight Z
        S.aYi.iKe.isOpen_compl S.bAM).agA }
  b2H := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ (hy | hy)
    · rcases hy with ⟨y, hy, hxy⟩
      cases Sum.inl_injective hxy
      exact Set.disjoint_left.mp S.b2H hx hy
    · rcases hy with ⟨y, hy⟩
      cases hy
  bMX := S.bMX
  collar := Sum.inl ∘ S.collar
  bYe := Sum.elim S.bYe
    (fun _ => S.bYe (S.bet.map (S.aP1.map 0)))
  b7j := ContMDiff.inl.comp_contMDiffOn S.b7j
  b7k := by
    rw [Set.image_comp]
    exact j9t _ S.b7k
  cC8 := by
    intro x hx
    exact S.cC8 hx
  drP := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sum.inl (S.drP (Set.mem_image_of_mem _ hx))
  bMk := by
    rw [Set.image_comp]
    exact isOpenMap_inl _ S.bMk
  cKM := by
    intro z s hs
    exact congrArg Sum.inl (S.cKM z s hs)
  deS := by
    intro z s hs
    exact congrArg Sum.inl (S.deS z s hs)
  b2I := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ (hy | hy)
    · rcases hy with ⟨y, hy, hxy⟩
      cases Sum.inl_injective hxy
      exact Set.disjoint_left.mp S.b2I (Set.mem_image_of_mem _ hx) (Or.inl hy)
    · rcases hy with hy | hy
      · rcases hy with ⟨y, hy, hxy⟩
        cases Sum.inl_injective hxy
        exact Set.disjoint_left.mp S.b2I (Set.mem_image_of_mem _ hx) (Or.inr hy)
      · rcases hy with ⟨y, hy⟩
        cases hy
  cover := by
    apply Set.eq_univ_of_forall
    intro x
    cases x with
    | inl x =>
        have hx : x ∈ S.ayh ∪ S.aGn ∪
            S.collar '' (Set.univ ×ˢ ({0} : Set ℝ)) := by
          rw [S.cover]
          trivial
        rcases hx with (hx | hx) | hx
        · exact Or.inl (Or.inl (Set.mem_image_of_mem _ hx))
        · exact Or.inl (Or.inr (Or.inl (Set.mem_image_of_mem _ hx)))
        · rcases hx with ⟨y, hy, rfl⟩
          exact Or.inr (Set.mem_image_of_mem _ hy)
    | inr x => exact Or.inl (Or.inr (Or.inr ⟨x, rfl⟩))
theorem bhQ.sumRight
    {X Y : l5.{u}} (Z : l5.{u})
    (h : bhQ X Y) :
    bhQ (X.sum Z) (Y.sum Z) := by
  rcases h with ⟨A, B, ⟨D⟩, ⟨S⟩⟩
  exact ⟨A, B.sum Z, ⟨D.sumRight Z (S.aP1.map 0)⟩, ⟨S.sumRight Z⟩⟩
theorem bhQ.z4G
    {X Y : l5.{u}} (Z : l5.{u})
    (h : Relation.ReflTransGen bhQ X Y) :
    Relation.ReflTransGen bhQ (X.sum Z) (Y.sum Z) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (hstep.sumRight Z)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology Manifold
namespace PoincareMT.Topology.Surface.afO
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
omit [T2Space M] in
theorem adN2 (e : D.ajr) (R : D.regions)
    (C : Qa (Qb ℝ (Fin 2)) M)
    (aHi : Qf (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    {m : ℕ} (c : Fin (m + 2) → ℝ) (hc : StrictMono c)
    (A : Fin (m + 1) → Qb ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ))
    (G : Fin (m + 1) → Qa ℝ ℝ)
    (f : Fin (m + 1) → ℝ → ℝ)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (G i).source)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (G i).target)
    (hsource : ∀ i, Icc (c i.castSucc) (c i.succ) ⊆ (G i).source)
    (dv5 : ∀ i x, x ∈ (G i).target → (A i).symm (x, f i x) ∈ C.source)
    (r7 : ∀ i t, t ∈ (G i).source →
      (D.edge e.1 e.2).map t = C ((A i).symm (G i t, f i (G i t))))
    (aAx : ∀ i t, t ∈ Icc (c i.castSucc) (c i.succ) →
      0 < (A i (deriv (C.symm ∘ (D.edge e.1 e.2).map) t)).1)
    (α β δ : Fin (m + 1) → ℝ) (hδ : ∀ i, 0 < δ i)
    (r30 : ∀ i, G i (c i.castSucc) ∈ Ioo (α i) (β i) ∧
      G i (c i.succ) ∈ Ioo (α i) (β i))
    (ajU : ∀ i x, x ∈ Ioo (α i) (β i) → ∀ z : ℝ, |z| < δ i →
      (A i).symm (x, f i x + z) ∈ C.source ∧
      (C ((A i).symm (x, f i x + z)) ∈ connectedComponentIn
        (acU D.centers D.radius)ᶜ R ↔ 0 < z))
    (aWZ aVw : Qb ℝ (Fin 2))
    (clh : 0 < (A 0 aWZ).2 - deriv (f 0) (G 0 (c 0)) * (A 0 aWZ).1)
    (b9X : 0 < (A (Fin.last m) aVw).2 -
      deriv (f (Fin.last m)) (G (Fin.last m) (c (Fin.last (m + 1)))) *
        (A (Fin.last m) aVw).1) :
    ∃ (d : Fin (m + 2) → Qb ℝ (Fin 2))
      (ℓ : Fin m → Qb ℝ (Fin 2) →L[ℝ] ℝ),
      d 0 = aWZ ∧ d (Fin.last (m + 1)) = aVw ∧
      (∀ j, d j ≠ 0) ∧
      (∀ i, 0 < (A i (d i.castSucc)).2 -
          deriv (f i) (G i (c i.castSucc)) * (A i (d i.castSucc)).1 ∧
        0 < (A i (d i.succ)).2 -
          deriv (f i) (G i (c i.succ)) * (A i (d i.succ)).1) ∧
      ∀ i : Fin m,
        d i.castSucc.succ = (A i.castSucc).symm (0, 1) ∧
        ℓ i (d i.castSucc.succ) = 0 ∧
        0 < ℓ i ((A i.castSucc).symm
          (1, deriv (f i.castSucc) (G i.castSucc (c i.castSucc.succ)))) ∧
        0 < ℓ i ((A i.succ).symm
          (1, deriv (f i.succ) (G i.succ (c i.castSucc.succ)))) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          C.symm ((D.edge e.1 e.2).map (c i.castSucc.succ)) + r • d i.castSucc.succ ∈ C.source ∧
          C (C.symm ((D.edge e.1 e.2).map (c i.castSucc.succ)) + r • d i.castSucc.succ) ∈
            connectedComponentIn (acU D.centers D.radius)ᶜ R := by
  have hstep (i : Fin (m + 1)) : c i.castSucc ≤ c i.succ :=
    (hc Fin.castSucc_lt_succ).le
  have dAF : ∀ i : Fin m,
      ∃ (d : Qb ℝ (Fin 2)) (ℓ : Qb ℝ (Fin 2) →L[ℝ] ℝ),
        d = (A i.castSucc).symm (0, 1) ∧ d ≠ 0 ∧
        0 < (A i.castSucc d).2 -
          deriv (f i.castSucc) (G i.castSucc (c i.castSucc.succ)) * (A i.castSucc d).1 ∧
        0 < (A i.succ d).2 -
          deriv (f i.succ) (G i.succ (c i.castSucc.succ)) * (A i.succ d).1 ∧
        ℓ d = 0 ∧
        0 < ℓ ((A i.castSucc).symm
          (1, deriv (f i.castSucc) (G i.castSucc (c i.castSucc.succ)))) ∧
        0 < ℓ ((A i.succ).symm
          (1, deriv (f i.succ) (G i.succ (c i.castSucc.succ)))) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          C.symm ((D.edge e.1 e.2).map (c i.castSucc.succ)) + r • d ∈ C.source ∧
          C (C.symm ((D.edge e.1 e.2).map (c i.castSucc.succ)) + r • d) ∈
            connectedComponentIn (acU D.centers D.radius)ᶜ R := by
    intro i
    have g2C : c i.castSucc.succ ∈ Icc (c i.castSucc.castSucc) (c i.castSucc.succ) :=
      right_mem_Icc.mpr (hstep i.castSucc)
    have dUZ : c i.castSucc.succ ∈ Icc (c i.succ.castSucc) (c i.succ.succ) :=
      left_mem_Icc.mpr (hstep i.succ)
    obtain ⟨d, ℓ, hd, hne, _, ia2, eN8, hzero, fZi, cAe, acX⟩ :=
      D.adN3 e R C aHi (A i.castSucc) (A i.succ)
        (G i.castSucc) (G i.succ) (f i.castSucc) (f i.succ)
        (hG i.castSucc) (hG i.succ) (hf i.castSucc) (hf i.succ)
        (dv5 i.castSucc) (dv5 i.succ)
        (r7 i.castSucc) (r7 i.succ)
        (hsource i.castSucc g2C) (hsource i.succ dUZ)
        (aAx i.castSucc _ g2C) (aAx i.succ _ dUZ)
        (r30 i.castSucc).2 (r30 i.succ).1 (hδ i.castSucc) (hδ i.succ)
        (ajU i.castSucc) (ajU i.succ)
    exact ⟨d, ℓ, hd, hne, by rw [ia2]; exact zero_lt_one,
      eN8, hzero, fZi, cAe, acX⟩
  choose kAg ℓ hinner using dAF
  let d : Fin (m + 2) → Qb ℝ (Fin 2) :=
    Fin.cases aWZ (Fin.lastCases aVw kAg)
  have fO : d 0 = aWZ := rfl
  have hlast : d (Fin.last (m + 1)) = aVw := by
    change Fin.cases aWZ (Fin.lastCases aVw kAg) (Fin.last m).succ = aVw
    rw [Fin.cases_succ, Fin.lastCases_last]
  have agG (i : Fin m) : d i.castSucc.succ = kAg i := by simp [d]
  have adN4 : aWZ ≠ 0 := by intro he; simp [he] at clh
  have adN5 : aVw ≠ 0 := by intro he; simp [he] at b9X
  have hnonzero : ∀ j, d j ≠ 0 := by
    intro j
    refine Fin.cases adN4 (fun k => ?_) j
    change (Fin.lastCases aVw kAg k : Qb ℝ (Fin 2)) ≠ 0
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa only [Fin.lastCases_last] using adN5
    · simpa only [Fin.lastCases_castSucc] using (hinner i).2.1
  have adN6 : ∀ i : Fin (m + 1),
      0 < (A i (d i.castSucc)).2 -
        deriv (f i) (G i (c i.castSucc)) * (A i (d i.castSucc)).1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.castSucc_zero, fO] using clh
    · rw [Fin.castSucc_succ, agG]
      exact (hinner i).2.2.2.1
  have adN7 : ∀ i : Fin (m + 1),
      0 < (A i (d i.succ)).2 -
        deriv (f i) (G i (c i.succ)) * (A i (d i.succ)).1 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.succ_last, hlast] using b9X
    · rw [agG]
      exact (hinner i).2.2.1
  refine ⟨d, ℓ, fO, hlast, hnonzero, fun i => ⟨adN6 i, adN7 i⟩, ?_⟩
  intro i
  rw [agG]
  exact ⟨(hinner i).1, (hinner i).2.2.2.2⟩
end PoincareMT.Topology.Surface.afO
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
structure aE6 (e : D.ajr) (R : D.regions)
    (C : Qa (Qb ℝ (Fin 2)) M) (a b : ℝ) where
  frame : Qb ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ)
  parameter : Qa ℝ ℝ
  lower : ℝ → ℝ
  left : ℝ
  right : ℝ
  d1t : ℝ
  d1u : ℝ
  fAn : ℝ
  iAk : left < a
  adO8 : b < right
  adO9 : parameter.source = Ioo left right
  ghJ : parameter.source ⊆ (D.edge e.1 e.2).map ⁻¹' C.target
  kQx : StrictMonoOn parameter parameter.source
  jlc : ContDiffOn ℝ ∞ parameter parameter.source
  s7T : ContDiffOn ℝ ∞ parameter.symm parameter.target
  a9X : ContDiffOn ℝ ∞ lower parameter.target
  kQz : ∀ x ∈ parameter.target, frame.symm (x, lower x) ∈ C.source
  cYV : ∀ t ∈ parameter.source,
    frame (C.symm ((D.edge e.1 e.2).map t)) = (parameter t, lower (parameter t))
  fFQ : ∀ t ∈ parameter.source,
    (D.edge e.1 e.2).map t = C (frame.symm (parameter t, lower (parameter t)))
  r4b : ∀ t ∈ Icc a b,
    0 < (frame (deriv (C.symm ∘ (D.edge e.1 e.2).map) t)).1
  kAn : parameter '' Icc a b = Icc (parameter a) (parameter b)
  ghI : Icc (parameter a) (parameter b) ⊆ parameter.target
  iG_left_lt : d1t < parameter a
  iG_right_lt : parameter b < d1u
  iG_width_pos : 0 < fAn
  iG : ∀ x ∈ Ioo d1t d1u, ∀ z : ℝ, |z| < fAn →
    frame.symm (x, lower x + z) ∈ C.source ∧
    (C (frame.symm (x, lower x + z)) ∈ acU D.centers D.radius ↔ z = 0) ∧
    (C (frame.symm (x, lower x + z)) ∈ connectedComponentIn
      (acU D.centers D.radius)ᶜ R ↔ 0 < z) ∧
    (0 ≤ z → C (frame.symm (x, lower x + z)) ∈ closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R))
structure aGE (e : D.ajr) (R : D.regions)
    (C : Qa (Qb ℝ (Fin 2)) M) (a b : ℝ) where
  count : ℕ
  count_pos : 0 < count
  cut : Fin (count + 1) → ℝ
  aof : StrictMono cut
  aJ7 : cut 0 = a
  aId : cut (Fin.last count) = b
  ceZ : ∀ i, cut i ∈ Ioo (0 : ℝ) 1
  piece : ∀ i : Fin count, D.aE6 e R C (cut i.castSucc) (cut i.succ)
namespace aE6
variable {D} {e : D.ajr} {R : D.regions}
  {C : Qa (Qb ℝ (Fin 2)) M} {a b : ℝ}
  (P : D.aE6 e R C a b)
omit [T2Space M]
theorem bEW : Icc a b ⊆ P.parameter.source := by
  rw [P.adO9]
  exact fun _ ht => ⟨P.iAk.trans_le ht.1, ht.2.trans_lt P.adO8⟩
theorem dyo (hab : a < b) : P.parameter a < P.parameter b :=
  P.kQx (P.bEW ⟨le_rfl, hab.le⟩)
    (P.bEW ⟨hab.le, le_rfl⟩) hab
theorem nxW :
    (fun x => C (P.frame.symm (x, P.lower x))) ''
      Icc (P.parameter a) (P.parameter b) = (D.edge e.1 e.2).map '' Icc a b := by
  rw [← P.kAn, image_image]
  exact image_congr (fun t ht => (P.fFQ t (P.bEW ht)).symm)
end aE6
namespace aGE
variable {D} {e : D.ajr} {R : D.regions}
  {C : Qa (Qb ℝ (Fin 2)) M} {a b : ℝ}
  (S : D.aGE e R C a b)
omit [T2Space M]
theorem aAR (i : Fin S.count) : S.cut i.castSucc < S.cut i.succ :=
  S.aof Fin.castSucc_lt_succ
theorem g2E (i : Fin (S.count + 1)) : S.cut i ∈ Icc a b := by
  constructor
  · simpa only [S.aJ7] using S.aof.monotone (Fin.zero_le i)
  · simpa only [S.aId] using S.aof.monotone (Fin.le_last i)
theorem jlz (i : Fin S.count) :
    Icc (S.cut i.castSucc) (S.cut i.succ) ⊆ Icc a b :=
  Icc_subset_Icc (S.g2E i.castSucc).1 (S.g2E i.succ).2
theorem eJM (i : Fin S.count) :
    Icc (S.cut i.castSucc) (S.cut i.succ) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ ht => ⟨(S.ceZ i.castSucc).1.trans_le ht.1,
    ht.2.trans_lt (S.ceZ i.succ).2⟩
end aGE
theorem adPa (e : D.ajr) (R : D.regions)
    (hR : R = D.biG e ∨ R = D.biH e)
    (C : Qa (Qb ℝ (Fin 2)) M)
    (hC : Qf (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qf (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    {a b : ℝ} (hab : a < b) (u7 : Icc a b ⊆ Ioo (0 : ℝ) 1)
    (lC : (D.edge e.1 e.2).map '' Icc a b ⊆ C.target) :
    Nonempty (D.aGE e R C a b) := by
  classical
  obtain ⟨n, c, hn, hc, fO, hlast, ahw, aiE⟩ :=
    D.adOi e R hR C hC aHi hab u7 lC
  refine ⟨⟨n, hn, c, hc, fO, hlast, ahw, fun i => Classical.choice ?_⟩⟩
  obtain ⟨A, G, h, l, r, α, β, δ, hl, hr, hGs, hGC, hmono, hG, apS, hh,
    hsource, aM4, hmap, mo, himage, htarget, hα, hβ, hδ, ajU⟩ := aiE i
  exact ⟨⟨A, G, h, l, r, α, β, δ, hl, hr, hGs, hGC, hmono, hG, apS, hh,
    hsource, aM4, hmap, mo, himage, htarget, hα, hβ, hδ, ajU⟩⟩
abbrev aoB :=
  {p : D.regions × D.ajr // p.1 = D.biG p.2 ∨ p.1 = D.biH p.2}
theorem adJn
    (chart : D.regions → D.centers)
    (lC : ∀ R : D.regions, closure (connectedComponentIn
      (acU D.centers D.radius)ᶜ R) ⊆
        (chartAt (Qb ℝ (Fin 2)) (chart R : M)).source)
    (cut : D.ajr → Bool → ℝ)
    (j8 : ∀ e t, cut e t ∈ Ioo (0 : ℝ) (1 / 3)) :
    Nonempty (∀ p : D.aoB,
      D.aGE p.1.2 p.1.1
        (chartAt (Qb ℝ (Fin 2)) (chart p.1.1 : M)).symm
        (cut p.1.2 false) (1 - cut p.1.2 true)) := by
  classical
  refine ⟨fun p => Classical.choice ?_⟩
  have hp := D.i8L j8 p.1.2
  have u7 : Icc (cut p.1.2 false) (1 - cut p.1.2 true) ⊆ Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨hp.1.trans_le ht.1, ht.2.trans_lt hp.2.2⟩
  apply D.adPa p.1.2 p.1.1 p.2 _
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞)) hp.2.1 u7
  rintro z ⟨t, ht, rfl⟩
  exact lC p.1.1 (frontier_subset_closure
    ((D.fF8 p.1.2 t (u7 ht) p.1.1).mpr p.2))
end afO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [ChartedSpace (Qb ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
theorem adJm :
    ∃ (chart : D.regions → D.centers)
      (P : ∀ p : D.vertices, aeO D.radius (p : M))
      (region : D.vertices → Bool × Bool → D.regions)
      (B : ∀ p, aeO.aqm (P p)
        (fun i => (chart (region p i) : M)))
      (cut : D.ajr → Bool → ℝ),
      (∀ x : D.regions, closure (connectedComponentIn (acU D.centers D.radius)ᶜ x) ⊆
        (chartAt (Qb ℝ (Fin 2)) (chart x : M)).source) ∧
      (∀ p, (P p).centers ⊆ (D.centers : Set M)) ∧
      (∀ p q, p ≠ q → Disjoint (P p).carrier (P q).carrier) ∧
      (∀ (p : D.vertices) (a : D.ajr),
        (p : M) ∉ (D.edge a.1 a.2).map '' Icc (0 : ℝ) 1 →
        Disjoint (P p).carrier ((D.edge a.1 a.2).map '' Icc (0 : ℝ) 1)) ∧
      (∀ p q, q ∈ (P p).carrier →
        (q ∈ acU D.centers D.radius ↔ q ∈ (P p).circles)) ∧
      (∀ p i, (P p).ab0 i ⊆ connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i)) ∧
      (∀ p i, (P p).a3F i ⊆ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i))) ∧
      (∀ p i, ((B p).face i).carrier ⊆ closure (connectedComponentIn
        (acU D.centers D.radius)ᶜ (region p i))) ∧
      (∀ p q, p ≠ q → ∀ i j, Disjoint ((B p).face i).carrier ((B q).face j).carrier) ∧
      (∀ (a : D.ajr) (terminal : Bool), cut a terminal ∈ Ioo (0 : ℝ) (1 / 3) ∧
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
            ∃ A : Qa ℝ ℝ,
              A (B (D.afi a terminal)).scale = cut a terminal ∧
              Icc 0 (B (D.afi a terminal)).scale ⊆ A.source ∧
              StrictMonoOn A A.source ∧ ContDiffOn ℝ ∞ A A.source ∧
              ContDiffOn ℝ ∞ A.symm A.target ∧
              ∀ u ∈ Icc 0 (B (D.afi a terminal)).scale,
                D.ahk a terminal (A u) =
                  (P (D.afi a terminal)).aBb s
                    (if k = 1 then (0, u) else (u, 0))) ∧
      (∀ a, (⋃ p, ⋃ i, ((B p).face i).carrier) ∩ D.ele cut a =
        {(D.edge a.1 a.2).map (cut a false),
          (D.edge a.1 a.2).map (1 - cut a true)}) ∧
      (∀ a, Disjoint (⋃ p, ⋃ i, ((B p).face i).carrier)
        ((D.edge a.1 a.2).map '' Ioo (cut a false) (1 - cut a true))) ∧
      ∃ N : Set M, IsOpen N ∧ (D.vertices : Set M) ⊆ N ∧
        N ⊆ ⋃ p, ⋃ i, ((B p).face i).carrier := by
  classical
  choose x hx wD hclosed hcompact lC using
    fun q : D.regions => D.nwY q (D.nwZ q q.property)
  let chart (q : D.regions) : D.centers := ⟨x q, hx q⟩
  obtain ⟨P, region, akf, hdisjoint, kO, hlocal, aus, eAa, _, _⟩ :=
    D.adQj
  have abp (p : D.vertices) (i : Bool × Bool) : (P p).a3F i ⊆
      (chartAt (Qb ℝ (Fin 2)) (chart (region p i) : M)).source :=
    (eAa p i).trans (lC (region p i))
  obtain ⟨ε, B, cut, hε, jg, hmatch⟩ := D.adQk
    P hlocal (fun p i => (chart (region p i) : M)) abp
  have j8 := fun a b => (hmatch a b).1
  have ads (a : D.ajr) (b : Bool) : ∃ d : Bool × Bool,
      (P (D.afi a b)).bKy d (B (D.afi a b)).scale =
        D.ahk a b '' Icc 0 (cut a b) := by
    obtain ⟨i, j, k, _, hk, hi, _⟩ := (hmatch a b).2
    exact (B (D.afi a b)).nwU i k hk hi
  refine ⟨chart, P, region, B, cut, lC, akf, hdisjoint, kO, hlocal,
    aus, eAa, ?_, ?_, hmatch,
    D.r4V P B hdisjoint hlocal cut j8 ads,
    D.kAi P B hdisjoint hlocal cut j8 ads, ?_⟩
  · intro p i
    exact ((B p).c1g_sector i).trans (eAa p i)
  · intro p q hpq i j
    exact (hdisjoint p q hpq).mono ((B p).d1r i)
      ((B q).d1r j)
  · refine ⟨⋃ p, (B p).neighborhood, isOpen_iUnion (fun p => (B p).nxt), ?_, ?_⟩
    · intro p hp
      exact mem_iUnion.mpr ⟨⟨p, hp⟩, (B ⟨p, hp⟩).nxu⟩
    · intro q hq
      obtain ⟨p, hp⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨p, (B p).nxv hp⟩
end afO
end PoincareMT.Topology.Surface
end
