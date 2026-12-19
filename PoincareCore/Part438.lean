/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import PoincareCore.Part434
import PoincareCore.Part435
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => IsCompact
local notation:max "Qe" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
private theorem lec {n : ℕ} (c : Fin (n + 1) → ℝ)
    {p : ℝ} (hp0 : c 0 < p) (dQp : p < c (Fin.last n)) :
    ∃ i : Fin n, p ∈ Icc (c i.castSucc) (c i.succ) := by
  classical
  have hex : ∃ k : Fin (n + 1), p < c k := ⟨Fin.last n, dQp⟩
  let j := Fin.find (fun k => p < c k) hex
  have hj : p < c j := Fin.find_spec hex
  have hjpos : 0 < j.val := by
    by_contra hn
    have hzero : j = 0 := Fin.ext (show j.val = 0 by omega)
    rw [hzero] at hj
    linarith
  let i : Fin n := ⟨j.val - 1, by have h := j.isLt; omega⟩
  have hij : i.succ = j := Fin.ext (by dsimp [i]; omega)
  refine ⟨i, ?_, hij ▸ hj.le⟩
  exact le_of_not_gt (Fin.find_min hex (show i.castSucc < j by
    rw [← hij]
    exact Fin.castSucc_lt_succ))
theorem uF0
    {gamma d : ℝ → d6} (hg : ContDiff ℝ ∞ gamma)
    {T a b : ℝ} (ha : 0 < a) (hb : b < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    {n : ℕ} (c : Fin (n + 1) → ℝ) (hc : StrictMono c)
    (fO : c 0 = a) (hlast : c (Fin.last n) = b)
    (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
    (G : Fin n → Qa ℝ ℝ) (f : Fin n → ℝ → ℝ)
    (lengths : Fin (n + 1) → ℝ)
    (B : ∀ i : Fin n,
      ajc
        (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
        (f i) (G i (c i.castSucc)) (G i (c i.succ))
        (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
        (L i (d (c i.succ))).1 (L i (d (c i.succ))).2
        (lengths i.castSucc) (lengths i.succ))
    (fq : ∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
      (B i).akV = segment ℝ (gamma (c i.castSucc))
        (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
      (B i).ajW = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + lengths i.succ • d (c i.succ)))
    (wD : ∀ i, (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U)
    (hadj : ∀ i j : Fin n, i.succ = j.castSucc →
      (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
        (gamma (c i.succ) + lengths i.succ • d (c i.succ))) :
    ∀ p ∈ Ioo a b, ∃ W : Set d6,
      IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ ⋃ i, (B i).carrier := by
  classical
  intro p hp
  let K := ⋃ i, (B i).carrier
  let E := (⋃ i, (B i).bqG) ∪
    (⋃ i, ⋃ (_ : c i.castSucc = a), (B i).akV) ∪
      (⋃ i, ⋃ (_ : c i.succ = b), (B i).ajW)
  have aB9 : IsClosed K := isClosed_iUnion_of_finite (fun i => (B i).aoL)
  have bSL : closure (interior K) = K :=
    Poincare.Topology.fF7
      (fun i => (B i).carrier) (fun i => (B i).aoL)
      (fun i => (B i).cPj)
  have hKsub : K ⊆ closure U := iUnion_subset (fun i => (wD i).1)
  have hpT : p ∈ Ioo (0 : ℝ) T := ⟨ha.trans hp.1, hp.2.trans hb⟩
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a b := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have h9V (k : Fin (n + 1)) : c k ∈ Ico (0 : ℝ) T :=
    ⟨ha.le.trans (j8 k).1, (j8 k).2.trans_lt hb⟩
  have hpK : gamma p ∈ K := by
    obtain ⟨i, hi⟩ := lec c (fO ▸ hp.1) (hlast ▸ hp.2)
    apply mem_iUnion.mpr
    refine ⟨i, (B i).aoL.frontier_subset ?_⟩
    apply (B i).b9t
    apply Or.inl (Or.inl (Or.inl ?_))
    rw [(fq i).1]
    exact ⟨p, hi, rfl⟩
  have d62 : Disjoint U (gamma '' Icc 0 T) := by
    have h : Disjoint (interior U) (frontier U) := disjoint_interior_frontier
    simpa only [hU.interior_eq, hfU] using h
  have fLy : gamma p ∈ gamma '' Icc 0 T := ⟨p, Ioo_subset_Icc_self hpT, rfl⟩
  have lee (i : Fin n) : ((B i).ajE false).map 0 = gamma (c i.castSucc) := by
    rw [erC]
    have h := dmT (L i).symm (B i)
    simp only [Prod.eta, (L i).symm_apply_apply] at h
    exact dQl (h.symm.trans (fq i).2.1)
  have lef (i : Fin n) : ((B i).ajE true).map 0 = gamma (c i.succ) := by
    rw [d65]
    have h := dau (L i).symm (B i)
    simp only [Prod.eta, (L i).symm_apply_apply] at h
    exact dQl (h.symm.trans (fq i).2.2)
  have h9W (i : Fin n) (right : Bool) :
      Qd (if right then (B i).ajW else (B i).akV) := by
    have h : Qd (((B i).ajE right).map '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image_of_continuousOn ((B i).ajE right).smooth.continuousOn
    exact (B i).aVu right ▸ h
  have hTop : Qd (⋃ i, (B i).bqG) :=
    isCompact_iUnion (fun i => (B i).eNT)
  have clh : Qd (⋃ i, ⋃ (_ : c i.castSucc = a), (B i).akV) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    have h := h9W i false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact h
  have b9X : Qd (⋃ i, ⋃ (_ : c i.succ = b), (B i).ajW) := by
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    have h := h9W i true
    simp only [↓reduceIte] at h
    exact h
  have dQq : Qd E := (hTop.union clh).union b9X
  have hpE : gamma p ∉ E := by
    rintro ((htop | hleft) | hright)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp htop
      exact disjoint_left.mp d62
        (oFx (B i) (wD i).2 hi) fLy
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hleft
      obtain ⟨hia, hi⟩ := mem_iUnion.mp hi
      have h := jxs (B i) false (wD i).2
        d62 ⟨hi, fLy⟩
      rw [mem_singleton_iff, lee] at h
      have hpi := hinj (Ioo_subset_Ico_self hpT) (h9V i.castSucc) h
      exact hp.1.ne' (hpi.trans hia)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hright
      obtain ⟨hib, hi⟩ := mem_iUnion.mp hi
      have h := jxs (B i) true (wD i).2
        d62 ⟨hi, fLy⟩
      rw [mem_singleton_iff, lef] at h
      have hpi := hinj (Ioo_subset_Ico_self hpT) (h9V i.succ) h
      exact hp.2.ne (hpi.trans hib)
  apply lgg hg j6 hinj l7 hpT
    hU hV hdisj hfU hfV aB9 bSL hKsub hpK
    (dQq.isClosed.isOpen_compl.mem_nhds hpE)
  intro z hz
  have cW := (oFy c hc fO hlast L G f lengths B
    fq hadj).2 hz.2
  rcases cW with ((jG | htop) | hleft) | hright
  · obtain ⟨t, ht, rfl⟩ := jG
    exact ⟨t, ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩, rfl⟩
  · exact False.elim (hz.1 (Or.inl (Or.inl htop)))
  · exact False.elim (hz.1 (Or.inl (Or.inr hleft)))
  · exact False.elim (hz.1 (Or.inr hright))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set PoincareMT TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem moT
    {M : Type*} [Qb M] [ChartedSpace E3 M] [T2Space M]
    (e : Qa M E3) (het : e.target = univ)
    (he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {K : Set M} (hK : Qd K) (hKs : K ⊆ e.source)
    (l7 : closure (interior K) = K)
    (c : Qa e8 M)
    (hc : ContMDiffOn CylModel (𝓡 3) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hcs : univ ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hct : c.target ⊆ e.source)
    (cW : frontier K = range (fun q : aZ => c (q, 0)))
    (kH : ∀ y ∈ c.target, y ∈ K ↔ (c.symm y).2 ≤ 0) :
    ∃ (r : ℝ) (b : Qa E3 M),
      0 < r ∧ r < δ ∧ Metric.closedBall 0 1 ⊆ b.source ∧ b.target ⊆ e.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ b b.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ b.symm b.target ∧
      b '' Metric.closedBall 0 1 = K ∧
      ∀ z : e8, |z.2| < r →
        Real.exp z.2 • (z.1 : E3) ∈ b.source ∧
        b (Real.exp z.2 • (z.1 : E3)) = c z := by
  let R : Diffeomorph CylModel CylModel e8 e8 ∞ := {
    toEquiv := (Equiv.refl aZ).prodCongr (Equiv.neg ℝ)
    contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
    contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg }
  let d := R.toHomeomorph.toOpenPartialHomeomorph.trans c
  have hdt : d.target = c.target := by simp [d]
  have hd0 (q : aZ) : d (q, 0) = c (q, 0) := by
    change c (q, -(0 : ℝ)) = c (q, 0)
    rw [neg_zero]
  have hds : univ ×ˢ Ioo (-δ) δ ⊆ d.source := by
    intro z hz
    refine ⟨mem_univ _, hcs ?_⟩
    change (z.1, -z.2) ∈ univ ×ˢ Ioo (-δ) δ
    exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hdf : frontier K = range (fun q : aZ => d (q, 0)) := by
    simpa only [hd0] using cW
  have eey (y : M) (hy : y ∈ d.target) : y ∈ K ↔ 0 ≤ (d.symm y).2 := by
    change y ∈ K ↔ 0 ≤ -(c.symm y).2
    rw [neg_nonneg]
    exact kH y (hdt ▸ hy)
  obtain ⟨v, hvs, hvt, hv, hvi, hvK⟩ := qns e het he hei
    hK hKs l7 d (hc.comp R.contMDiff.contMDiffOn inter_subset_right)
    (R.symm.contMDiff.comp_contMDiffOn (hci.mono inter_subset_left)) hδ hds
    (hdt.symm ▸ hct) hdf eey
  have hzero (q : aZ) : (q, (0 : ℝ)) ∈ c.source :=
    hcs ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
  have hcv : c '' (univ ×ˢ ({0} : Set ℝ)) = v '' Metric.sphere 0 1 := by
    rw [v.bF5 hvs hvK, cW]
    ext y
    constructor
    · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact mem_range_self q
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  let W : Opens e8 := ⟨(c.trans v.symm).source ∩ (univ ×ˢ Ioo (-δ) δ),
    (c.trans v.symm).open_source.inter (isOpen_univ.prod isOpen_Ioo)⟩
  have aTp (q : aZ) : (q, (0 : ℝ)) ∈ W := by
    refine ⟨⟨hzero q, ?_⟩, mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
    obtain ⟨x, hx, hxq⟩ := hcv.subset
      (mem_image_of_mem c (show (q, (0 : ℝ)) ∈ univ ×ˢ ({0} : Set ℝ) from ⟨mem_univ _, rfl⟩))
    change c (q, 0) ∈ v.target
    exact hxq ▸ v.map_source (hvs (Metric.sphere_subset_closedBall hx))
  obtain ⟨η, hη, hηW⟩ := aOB.dn3 W aTp
  let ε := min η δ
  have hε : 0 < ε := lt_min hη hδ
  have hεs : univ ×ˢ Ioo (-ε) ε ⊆ c.source := by
    intro z hz
    exact (hηW z ((abs_lt.mpr hz.2).trans_le (min_le_left _ _))).1.1
  have hεv : c '' (univ ×ˢ Ioo (-ε) ε) ⊆ v.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hηW z ((abs_lt.mpr hz.2).trans_le (min_le_left _ _))).1.2
  have mo (q : aZ) (t : ℝ) (ht : 0 < t) (hte : t < ε) :
      c (q, t) ∉ v '' Metric.closedBall 0 1 := by
    rw [hvK]
    have hz : (q, t) ∈ c.source := hεs ⟨mem_univ _, by constructor <;> linarith⟩
    intro hcK
    have h := (kH _ (c.map_source hz)).mp hcK
    rw [c.left_inv hz] at h
    exact (not_le_of_gt ht) h
  obtain ⟨r, b, hr, hre, hbs, hbt, hb, hbi, hbK, hmatch⟩ :=
    Poincare.qnt v hvs hv hvi c hc hci hε hεs hεv hcv mo
  exact ⟨r, b, hr, hre.trans_le (min_le_right _ _), hbs, hbt ▸ hvt, hb, hbi,
    hbK.trans hvK, hmatch⟩
end Poincare.Manifold.kG
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaNs
    {ι κ α ν E β : Type*} [Fintype ι] [Fintype κ] [Finite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ (κ → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D₀ : Set (lY ι κ L)} (bD : aiV ι κ L e D₀)
    (c : aA6 e (closure (p7 ι κ L \ D₀)) ν)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    {P : Set (lY ι κ L)} (hP : IsCompact P) (heP : j3 e P)
    (hRP : closure (p7 ι κ L \ D₀) ⊆ interior P)
    (heB : j3 e (P \ ⋃ i,c.collar i))
    (aCk : frontier (P \ ⋃ i,c.collar i) = frontier P ∪ ⋃ i,c.ports i)
    (f : lY ι κ L → E) (hf : Continuous f)
    (asx : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hfi : InjOn f (P \ ⋃ i,c.collar i))
    (C : ν × Bool → Set E) (hC : ∀ i, c8 V3 (C i) (f '' c.ports i))
    (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (kS : ∀ i, (f '' (P \ ⋃ j,c.collar j)) ∩ C i = f '' c.ports i)
    {W : Set E} (hW : W = (f '' (P \ ⋃ i,c.collar i) ∪ ⋃ i,C i) \ f '' frontier P)
    (hDW : (f '' c.carrier ∪ ⋃ i,C i) ⊆ W)
    (atlas : β → OpenPartialHomeomorph W V3) (ha : j3 atlas univ)
    (hrep : ∀ j, ∃ (A : Set E) (a : E → V3), fF a A ∧
      ∀ x ∈ (atlas j).source, (x : E) ∈ A ∧ atlas j x = a x)
    (hI : alo atlas ((Subtype.val : W → E) ⁻¹' (f '' c.carrier ∪ ⋃ i,C i)))
    (hDc : IsCompact ((Subtype.val : W → E) ⁻¹' (f '' c.carrier ∪ ⋃ i,C i))) :
    let R := closure (p7 ι κ L \ D₀)
    ∃ (Q : ν × Bool → Set (lY ι κ L)) (t : Finset (ν × Bool)),
      (∀ i, IsCompact (Q i) ∧ frontier (Q i) = c.ports i ∧
        aPk V3 (Q i) (c.ports i) ∧ Q i ⊆ interior R) ∧
      Pairwise (fun i j : t => Disjoint (Q i) (Q j)) ∧
      let O := (⋃ i : t,Q i)ᶜ
      ∃ hO : IsOpen O, frontier R ⊆ O ∧ (O ∩ interior R).Nonempty ∧
      ∃ a : (α ⊕ β) → OpenPartialHomeomorph (lY ι κ L) V3,
        (∀ i, a (Sum.inl i) = (e i).restrOpen O hO) ∧ alo a R ∧
        aIT e a (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' O) ∧
        aIT a e (ContinuousMap.id R) ((Subtype.val : R → lY ι κ L) ⁻¹' O) := by
  classical
  subst W
  have heR := bD.dX2 he hdim hi
  let R := closure (p7 ι κ L \ D₀)
  let B := P \ ⋃ i,c.collar i
  let W := (f '' B ∪ ⋃ i,C i) \ f '' frontier P
  obtain ⟨Q,t,hQ,cD7,hAc,ds9,heA,hAf,_,hAC,xO,_,aeG,_⟩ :=
    bD.aaNt L c he hdim hi
  let A := R \ ⋃ i : t,interior (Q i)
  let T := f '' A ∪ ⋃ i : t,C i
  let AP := P \ ⋃ i : t,interior (Q i)
  let V := (f '' AP ∪ ⋃ i : t,C i) \ f '' frontier P
  have hCB : c.carrier ⊆ B := fun _ hx => ⟨interior_subset (hRP hx.1),hx.2⟩
  have mEk (i : ν × Bool) : (f '' c.carrier) ∩ C i = f '' c.ports i := by
    apply Subset.antisymm
    · exact (inter_subset_inter_left _ (image_mono hCB)).trans (kS i).subset
    · exact subset_inter (image_mono (c.f51 i))
        ((kS i).symm.subset.trans inter_subset_right)
  obtain ⟨x,hx⟩ := ds9.nonempty
  have hcc : connectedComponentIn (f '' c.carrier ∪ ⋃ i,C i) (f x) = T :=
    qNy c.dfT hAC hx (xO x hx)
      c.ports c.f51 t aeG f hf (hfi.mono hCB) C hC hdis mEk
  have hxD : f x ∈ f '' c.carrier ∪ ⋃ i,C i := Or.inl (mem_image_of_mem f (hAC hx))
  have hIT := qNz hDW atlas hI hDc hxD hcc
  have hTD : T ⊆ f '' c.carrier ∪ ⋃ i,C i :=
    hcc.symm.subset.trans (connectedComponentIn_subset _ _)
  obtain ⟨hVW,hVopen,H,hHF,hHR⟩ := c.qNA hP heP hRP heB aCk
    Q t (fun i => (hQ i).1) (fun i => (hQ i).2.1) (fun i => (hQ i).2.2.1)
    (fun i => (hQ i).2.2.2) cD7 hAC aeG f hf hfi C hC hdis kS
  let : Nonempty (interior P) := ⟨⟨x,hRP hx.1⟩⟩
  obtain ⟨M,hMs,_,c0r⟩ := qNB
    isOpen_interior hVW hVopen H
  have hTV : T ⊆ V := by
    intro y hy
    refine ⟨?_,(hDW (hTD hy)).2⟩
    have mEl : A ⊆ AP := fun _ hz => ⟨interior_subset (hRP hz.1),hz.2⟩
    exact union_subset_union (image_mono mEl) subset_rfl hy
  have hMT : M '' R = (Subtype.val : W → E) ⁻¹' T :=
    qNC H M c0r hRP hTV hHR
  let O := (⋃ i : t,Q i)ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun i : t => (hQ i).1.isClosed).isOpen_compl
  have cW : frontier R ⊆ O := by
    intro y hy hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    exact hy.2 ((hQ i).2.2.2 hi)
  have dA8 : (O ∩ interior R).Nonempty := by
    obtain ⟨y,hy⟩ := (heA.cDZ ds9).nonempty
    refine ⟨y,?_,interior_mono (show A ⊆ R from sdiff_subset) hy⟩
    intro hh
    obtain ⟨i,hi⟩ := mem_iUnion.mp hh
    have auv : y ∈ frontier (Q i) := ⟨subset_closure hi,fun hint =>
      (interior_subset hy).2 (mem_iUnion.mpr ⟨i,hint⟩)⟩
    have mEm : y ∈ frontier A := hAf.symm.subset
      (Or.inr (mem_iUnion.mpr ⟨i,(hQ i).2.1.subset auv⟩))
    exact mEm.2 hy
  have hcover : M.source ∪ O = univ := by
    rw [hMs]
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ ⋃ i : t,Q i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact Or.inl (hRP (interior_subset ((hQ i).2.2.2 hi)))
    · exact Or.inr hy
  have hMF : ∀ y ∈ M.source ∩ O,(M y : E) = f y := by
    intro y hy
    have hyP : y ∈ interior P := hMs.subset hy.1
    rw [c0r ⟨y,hyP⟩]
    exact hHF ⟨y,hyP⟩ ⟨interior_subset hyP,fun hi =>
      hy.2 (iUnion_mono (fun _ => interior_subset) hi)⟩
  obtain ⟨a,hold,hnew,haR,yI,ano⟩ := qND
    M e heR atlas ha f asx hrep hO hcover cW hMF
  have hIR : alo a R := hIT.qNE haR M
    (hRP.trans hMs.symm.subset) hMT (by
      intro i j
      rw [←hnew j]
      exact haR.compatible i (Sum.inr j))
  exact ⟨Q,t,hQ,cD7,hO,cW,dA8,a,hold,hIR,yI,ano⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 1200000
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
open Classical in
theorem oG.aaJm
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {R S E D : Set X}
    (s : oG e S) (he : j3 e R) (hR : Qd R)
    (hSR : S ⊆ interior R)
    (hn : ¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B S))
    (hE : IsClosed E) (hER : E ⊆ R)
    (Q : Qa X V3) (G : SimplicialComplex ℝ V3)
    (hDQ : D ⊆ Q.source)
    (hQ : ∀ a, (e a).symm.trans Q ∈ jz V3)
    (hCQ : S ∩ frontier E ⊆ Q.source)
    (hG : G.faces.Finite) (hGs : G.space = Q '' (S ∩ frontier E))
    (hpres : asa G.space)
    (hGc : ∀ a ∈ G.faces, a.card ≤ 2)
    (hdegree : ∀ v : G.vertices,
      (G.lJ.pZ.neighborSet v).ncard = 2)
    (mD : ∀ w ∈ G.space, ∀ O : Set V3, IsOpen O → w ∈ O →
      ∃ C : Qa V3 C3,
        w ∈ C.source ∧ C.source ⊆ O ∩ Q.target ∧
        (∀ z ∈ C.source, Q.symm z ∈ interior R) ∧ C w = 0 ∧
        k7 C C.source ∧
        k7 C.symm C.target ∧
        (∀ x ∈ C.source, Q.symm x ∈ S ↔ (C x).2 = 0) ∧
        ∀ x ∈ C.source, Q.symm x ∈ frontier E ↔ (C x).1.1 = 0)
    (hmin : ∀ d : Set X × Qa X V3 × SimplicialComplex ℝ V3,
      (Nonempty (oG e d.1) ∧ d.1 ⊆ interior R ∧
        (¬ ∃ B, B ⊆ R ∧ Nonempty (adW e B d.1)) ∧
        D ⊆ d.2.1.source ∧
        (∀ a, (e a).symm.trans d.2.1 ∈ jz V3) ∧
        d.1 ∩ frontier E ⊆ d.2.1.source ∧
        d.2.2.faces.Finite ∧ d.2.2.space = d.2.1 '' (d.1 ∩ frontier E) ∧
        asa d.2.2.space ∧
        (∀ a ∈ d.2.2.faces, a.card ≤ 2) ∧
        (∀ v : d.2.2.vertices,
          (d.2.2.lJ.pZ.neighborSet v).ncard = 2) ∧
        ∀ w ∈ d.2.2.space, ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ C : Qa V3 C3,
            w ∈ C.source ∧ C.source ⊆ O ∩ d.2.1.target ∧
            (∀ z ∈ C.source, d.2.1.symm z ∈ interior R) ∧ C w = 0 ∧
            k7 C C.source ∧
            k7 C.symm C.target ∧
            (∀ x ∈ C.source, d.2.1.symm x ∈ d.1 ↔ (C x).2 = 0) ∧
            ∀ x ∈ C.source, d.2.1.symm x ∈ frontier E ↔ (C x).1.1 = 0) →
      Nat.card (ConnectedComponents G.space) ≤
        Nat.card (ConnectedComponents d.2.2.space))
    (heE : j3 e E)
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2}
    (p : P2 → X) (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space = S ∩ E)
    (hpp : ∀ z∈K.space,p z∈frontier E ↔ z∈B)
    (J0 : SimplicialComplex ℝ P2) (bze : Convex ℝ J0.space)
    (f : P2 → X) (hf : e5 e f J0.space) (hfi : InjOn f J0.space)
    (hfE : MapsTo f J0.space E)
    (aBq : ∀ z∈J0.space,f z∈frontier E ↔ z∈frontier J0.space)
    (C : aIt J0.space K.space f p B)
    (M : aIt K.space J0.space p f (frontier J0.space))
    (aag : ¬ ∃ i,∃ (n : ℕ) (L : Polygon P2 (n+3)),Function.Injective L ∧
      L.vH ∧ L.boundary ℝ=C.pieces i ∧
      closure L.inside⊆interior K.space\B) :
    ∀ i,c8 ℝ (M.pieces i) (M.pieces i∩frontier J0.space) := by
  have cN5 := s.qTC heE K hK p hp hpi hps hpp
  have aaKt : ¬ ∃ i,Disjoint (M.pieces i) (frontier J0.space) := by
    intro hc
    obtain ⟨i,n,m,L,T,hLi,hL,hLb,hLK,hTi,hT,hd,hj,hji,bt2,hjE,kZ,agL⟩ :=
      aaHY J0 bze hf hfi hfE aBq
        hpp hps C M hc
    have hLA : L.boundary ℝ⊆interior K.space := hLK.trans cN5
    have lU := s.qSy he hR hSR hn
      hE hER Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
      (K.adC hK) p hp.continuousOn hpi hps hpp
      L hL hLi hLA hd f hj hji (fun z hz => hjE (mem_image_of_mem f hz)) kZ agL
    exact aag ⟨i,n,L,hLi,hL,hLb,lU⟩
  intro i
  rcases M.models i with hd | ⟨_,_,_,_,_,hc⟩
  · exact hd
  · exact (aaKt ⟨i,hc⟩).elim
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
noncomputable local instance afyq : DecidableEq P2 :=
  fun _ _ => Classical.propDecidable _
theorem aaFs
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {R : Set X}
    (hR : Qd R) (he : j3 e R)
    (J K : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (hK : K.faces.Finite)
    {q rim : Set P2} (bmC : c8 P2 J.space q)
    {f g : P2 → X}
    (hf : e5 e f J.space) (hg : e5 e g K.space)
    (hfi : InjOn f J.space) (hgi : InjOn g K.space)
    (hfR : MapsTo f J.space R) (hgR : MapsTo g K.space R)
    (aBq : ∀ x ∈ J.space,f x ∈ frontier R ↔ x ∈ q)
    (aQQ : ∀ x ∈ K.space,g x ∈ frontier R ↔ x ∈ rim)
    (cVm : ¬∃ F : C(J.space,frontier R),∀ x : q,
      (F ⟨x,bmC.1 x.property⟩ : X) = f x)
    (fq : ∀ x ∈ J.space,f x ∈ g '' K.space → f x ∈ frontier R →
      ∃ B : aes e (f '' J.space) (g '' K.space) (f x) true,
        (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ J.space,f x ∈ g '' K.space → f x ∈ interior R →
      Nonempty (aes e (f '' J.space) (g '' K.space) (f x) false))
    (ai4 : ∀ k : P2 → X,
      e5 e k J.space → IsEmbedding (fun x : J.space => k x) →
      MapsTo k J.space R → (∀ x ∈ J.space,k x ∈ frontier R ↔ x ∈ q) →
      (¬∃ F : C(J.space,frontier R),∀ x : q,
        (F ⟨x,bmC.1 x.property⟩ : X) = k x) →
      (∀ x ∈ J.space,k x ∈ g '' K.space → k x ∈ frontier R →
        ∃ B : aes e (k '' J.space) (g '' K.space) (k x) true,
          (∀ z ∈ B.coordinates.source,B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source,B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) →
      (∀ x ∈ J.space,k x ∈ g '' K.space → k x ∈ interior R →
        Nonempty (aes e (k '' J.space) (g '' K.space) (k x) false)) →
      Nat.card (ConnectedComponents (J.space ∩ f ⁻¹' (g '' K.space) : Set P2)) ≤
        Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (g '' K.space) : Set P2)))
    (C : aIt J.space K.space f g rim)
    (M : aIt K.space J.space g f q)
    (awT : ∀ j,c8 ℝ (M.pieces j) (M.pieces j ∩ q))
    (i : C.right.lJ.pZ.ConnectedComponent)
    {D U E : Set P2}
    (hD : c8 P2 D (U ∪ C.pieces i))
    (hU : c8 ℝ U (U ∩ C.pieces i))
    (hDK : D ⊆ K.space) (dtB : D ∩ rim = U)
    (kS : D ∩ (⋃ j,C.pieces j) = C.pieces i)
    (hE : Qd E) (hcover : K.space ⊆ D ∪ E) (agh : D ∩ E = C.pieces i) : False := by
  classical
  let := M.dtC
  have apy : ∀ x ∈ J.space,∀ y ∈ K.space,f x = g y → (x ∈ q ↔ y ∈ rim) := by
    intro x hx y hy hxy
    rw [←aBq x hx,←aQQ y hy,hxy]
  obtain ⟨j,a,b,c,d,hab,hcd,hW,hZ,hWq,ftC,haq,hbq,hcr,hdr,
    bNl,_,himage,ha,hb,hrest⟩ :=
    C.qSJ M hfi hgi apy awT i
  have hUZ : U ∩ C.pieces i = C.pieces i ∩ rim := by
    apply Subset.antisymm
    · exact fun x hx => ⟨hx.2,(dtB.superset hx.1).2⟩
    · exact fun x hx => ⟨dtB.subset ⟨hD.1 (Or.inr hx.1),hx.2⟩,hx.1⟩
  have kex : U ∩ C.pieces i = {c,d} := hUZ.trans ftC
  have htrace : D ∩ g ⁻¹' (f '' J.space) = C.pieces i := by
    rw [←kS,←C.cover,C.bcY]
    ext x
    exact ⟨fun h => ⟨h.1,hDK h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  have aiE : ⋃ j,M.pieces j = J.space ∩ f ⁻¹' (g '' K.space) :=
    M.cover.symm.trans M.bcY
  have aaFt (x : P2) (hx : x ∈ K.space) :
      g x ∈ frontier R ↔ x ∈ K.space ∩ rim :=
    (aQQ x hx).trans (and_iff_right hx).symm
  have aaFu : D ∩ (K.space ∩ rim) = U := by
    rw [←inter_assoc,inter_eq_left.mpr hDK,dtB]
  obtain ⟨k,hk,hki,hkR,hkp,_,_,hcount,f66,hkb,aOh,_⟩ :=
    dO.Annuli.aaFv hR he J K hJ hK bmC inter_subset_left
      hW haq hbq hab bNl hD (kex ▸ hU) hZ kex hcd hDK aaFu
      hE hcover agh hf hg hfi hgi hfR hgR aBq aaFt himage ha hb htrace
      cVm hrest fq hinterior M.pieces (fun j => (M.topology j).1.isClosed)
      M.disjoint aiE (fun j => (M.topology j).2.1)
  exact (not_lt_of_ge (ai4 k hk hki hkR hkp f66 hkb aOh)) hcount
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaVN
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    (A B M L : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (G : ∀ i, Square ≃ₜ M i) (hMB : ∀ i, M i ⊆ B i) (flip side : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G i ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G i _).property⟩ : E × ℝ) =
        ((G i ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    (kH : ∀ i t, (G i (ag3 (side i) t) : E) =
      AffineMap.lineMap (G i (ag3 (side i) 0) : E) (G i (ag3 (side i) 1) : E) (t : ℝ))
    (hball : ∀ i, c8 ℝ (L i)
      {(G i (ag3 (side i) 0) : E),(G i (ag3 (side i) 1) : E)})
    (hL : L false = L true)
    (t s : I) (hpoint : (G false (ag3 (side false) t) : E) =
      G true (ag3 (side true) s)) :
    (G false (ag3 (side false) t) : E) ∈ akL (H false) ↔
      (G true (ag3 (side true) s) : E) ∈ akL (H true) := by
  have bkM := hball false
  rw [hL] at bkM
  have aqI := bkM.fus (hball true)
  have hne : (G true (ag3 (side true) 0) : E) ≠ G true (ag3 (side true) 1) := by
    intro h
    have he := (G true).injective (Subtype.ext h)
    have ht := congrArg (fun z : Square => (z : ℝ × ℝ).2) he
    exact zero_ne_one ht
  have w8 := (kH false t).symm.trans (hpoint.trans (kH true s))
  have u7 : (t : ℝ) = (s : ℝ) ∨ (t : ℝ) = 1-(s : ℝ) := by
    rcases pair_eq_pair_iff.mp aqI with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [h0,h1] at w8
      exact Or.inl (AffineMap.lineMap_injective ℝ hne w8)
    · rw [h0,h1,←AffineMap.lineMap_apply_one_sub] at w8
      have ht := AffineMap.lineMap_injective ℝ hne w8
      exact Or.inr (by linarith)
  have hmem (i : Bool) (v : I) :
      (G i (ag3 (side i) v) : E) ∈ akL (H i) ↔ (v : ℝ) ∈ Icc (1/4 : ℝ) (3/4) := by
    have hc : ((H i).symm ⟨G i (ag3 (side i) v),hMB i (G i _).property⟩ : E × ℝ).2 =
        (afQ (flip i) v : ℝ) := by
      cases hb : side i
      · exact congrArg Prod.snd (dYv (H i) (G i)
          (hMB i) (flip i) (oA i) 0 v)
      · exact congrArg Prod.snd (dYv (H i) (G i)
          (hMB i) (flip i) (oA i) 1 v)
    rw [kgv (H i) ⟨_,hMB i (G i _).property⟩,hc]
    exact qY1 (flip i) v
  rw [hmem false t,hmem true s]
  rcases u7 with h | h
  · rw [h]
  · rw [h]
    constructor <;> intro ht <;> constructor <;> linarith [ht.1,ht.2]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem qYg
    {E : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hH : H.f8)
    (b : Bool) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = range (fun a : A => (aEG H a b : E)) := by
  obtain ⟨f,hf,hval⟩ := hH
  obtain ⟨L,hL,hLs,hLf⟩ := hf
  have hp : fF (Prod.fst : E × ℝ → E) (A ×ˢ I) :=
    ⟨L,hL,hLs,L.wY
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap⟩
  obtain ⟨N,hN,hNs⟩ := hp.a9z
  have hNA : N.space = A := hNs.trans (by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hy.1
    · intro hx; exact ⟨(x,0),⟨hx,by norm_num⟩,rfl⟩)
  let a : E →ᴬ[ℝ] (E × ℝ) := (ContinuousAffineMap.id ℝ E).prod
    (ContinuousAffineMap.const ℝ E (if b then (1 : ℝ) else 0))
  have ha : fF a A :=
    ⟨N,hN,hNA,N.wY a⟩
  have aFg : MapsTo a A (A ×ˢ I) := by
    intro x hx
    exact ⟨hx,by cases b <;> norm_num [a]⟩
  obtain ⟨K,hK,hKs⟩ := (fF.comp
    ⟨L,hL,hLs,hLf⟩ ha aFg).a9z
  refine ⟨K,hK,hKs.trans ?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,hval ⟨a x,aFg hx⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,(hval ⟨a x,aFg x.property⟩).symm⟩
theorem gTa
    {E ι : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A B : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = ⋃ i, as0 (H i) := by
  classical
  choose K hK hKs using fun z : ι × Bool =>
    qYg (H z.1) (hH z.1) z.2
  obtain ⟨N,hN,hNs,_⟩ := SimplicialComplex.bcW K hK
  refine ⟨N,hN,hNs.trans ?_⟩
  ext x
  simp only [mem_iUnion,hKs,mem_range,as0]
  constructor
  · rintro ⟨⟨i,b⟩,a,ha⟩
    exact ⟨i,⟨a,b⟩,ha⟩
  · rintro ⟨i,⟨a,b⟩,ha⟩
    exact ⟨⟨i,b⟩,a,ha⟩
theorem qYh
    {E ι : Type*} [Qc E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Finite ι] {A B : ι → Set E}
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i) (hH : ∀ i, (H i).f8) :
    LocallyPathConnectedSpace (⋃ i, as0 (H i) : Set E) := by
  obtain ⟨K,hK,hKs⟩ := gTa H hH
  rw [← hKs]
  exact K.locallyPathConnectedSpace_of_finite hK
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def a8m {E ι : Type*} [Qb E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (i : ι) (x : A i) (b : Bool) : (⋃ i, as0 (H i) : Set E) :=
  ⟨aEG (H i) x b,mem_iUnion.mpr ⟨i,⟨(x,b),rfl⟩⟩⟩
theorem aaWJ {E ι : Type*} [Qb E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (i : ι) (b : Bool) : Continuous (fun x => a8m H i x b) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (H i).continuous).comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
theorem aaWK
    {E ι : Type*} [TopologicalSpace E] [T2Space E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hA : ∀ i, IsCompact (A i))
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (hτ : Function.Involutive τ)
    (rP : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b)) :
    let q := bGY.projection τ hτ
    let m := fun i (x : A i) => q (a8m H i x false)
    (∀ i, ∃ G : A i ≃ₜ range (m i), ∀ x, (G x : bGY.Model τ hτ) = m i x) ∧
    (∀ i (x : A i), q (a8m H i x true) = m i x) ∧
    (⋃ i, range (m i)) = univ := by
  classical
  let q := bGY.projection τ hτ
  let m := fun i (x : A i) => q (a8m H i x false)
  have htop (i : ι) (x : A i) : q (a8m H i x true) = m i x := by
    have aaWL : τ (a8m H i x false) = a8m H i x true :=
      Subtype.ext (rP i x false)
    rw [←aaWL]
    exact bGY.mHS τ hτ _
  refine ⟨?_,htop,?_⟩
  · intro i
    have hmc : Continuous (m i) :=
      (bGY.continuous_projection τ hτ).comp (aaWJ H i false)
    have hmi : Function.Injective (m i) := by
      intro x y hxy
      rcases (bGY.clW τ hτ _ _).mp hxy with h | h
      · have hh := congrArg (fun z : (⋃ i, as0 (H i) : Set E) => (z : E)) h
        have hv := (H i).injective (Subtype.ext hh)
        exact Subtype.ext (congrArg (fun z : (A i ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).1) hv)
      · have hh := congrArg (fun z : (⋃ i, as0 (H i) : Set E) => (z : E)) h
        rw [rP] at hh
        have hv := (H i).injective (Subtype.ext hh)
        have ht := congrArg (fun z : (A i ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).2) hv
        norm_num [a8m,aEG] at ht
    let : CompactSpace (A i) := isCompact_iff_compactSpace.mp (hA i)
    exact ⟨(hmc.isClosedEmbedding hmi).isEmbedding.toHomeomorph,fun _ => rfl⟩
  · apply Subset.antisymm (subset_univ _)
    intro z _
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨i,⟨⟨y,b⟩,hy⟩⟩ := mem_iUnion.mp x.property
    have hx : x = a8m H i y b := Subtype.ext hy.symm
    change q x ∈ ⋃ i, range (m i)
    rw [hx]
    cases b
    · exact mem_iUnion.mpr ⟨i,⟨y,rfl⟩⟩
    · exact mem_iUnion.mpr ⟨i,⟨y,(htop i y).symm⟩⟩
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qYP
    {E X : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (s : Bool → K.acf 3)
    (D : ∀ i, axw K g S (s i).1) (k : ∀ i, (D i).aP7)
    (A B : Bool → Set E) (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (G : ∀ i, Square ≃ₜ (D i).carrier (k i))
    (hMB : ∀ i, (D i).carrier (k i) ⊆ B i) (flip side : Bool → Bool)
    (hW : ∀ i x, (G i x : E) ∈ (D i).arc ((D i).cap (k i) false) ↔ (x : ℝ × ℝ).2 = 0)
    (hZ : ∀ i x, (G i x : E) ∈ (D i).arc ((D i).cap (k i) true) ↔ (x : ℝ × ℝ).2 = 1)
    (hL : ∀ i b x, (G i x : E) ∈ (D i).side (k i) b ↔ (x : ℝ × ℝ).1 = if b then 1 else 0)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G i ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G i _).property⟩ : E × ℝ) =
        ((G i ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    (axC : ∀ i b t, (G i (ag3 b t) : E) =
      AffineMap.lineMap (G i (ag3 b 0) : E) (G i (ag3 b 1) : E) (t : ℝ))
    (t u : I) (hpoint : (G false (ag3 (side false) t) : E) = G true (ag3 (side true) u))
    (kO : g (G false (ag3 (side false) t)) ∉ S) :
    (D false).side (k false) (side false) = (D true).side (k true) (side true) ∧
    (beA (H false)
      ⟨G false (ag3 (side false) t),hMB false (G false _).property⟩ : E) =
      beA (H true)
        ⟨G true (ag3 (side true) u),hMB true (G true _).property⟩ := by
  have hx₀ : (G false (ag3 (side false) t) : E) ∈ (D false).ci1 (k false) (side false) :=
    ((D false).e1T hgi (s false).2.1 _ _).subset
      ⟨(hL false _ _).mpr rfl,kO⟩
  have hx₁ : (G false (ag3 (side false) t) : E) ∈ (D true).ci1 (k true) (side true) :=
    ((D true).e1T hgi (s true).2.1 _ _).subset
      ⟨hpoint.symm ▸ (hL true _ (ag3 (side true) u)).mpr rfl,kO⟩
  have heq := ((D false).iPZ (D true) hgi
    (s false).2.1 (s true).2.1 (k false) (side false) (k true) (side true)
    ⟨_,hx₀,hx₁⟩).2.1
  refine ⟨heq,?_⟩
  exact aaVI A B
    (fun i => (D i).carrier (k i)) (fun i => (D i).side (k i) (side i))
    H G hMB flip side oA (fun i => axC i (side i))
    (fun i => (D i).mNg (k i) (G i) (hW i) (hZ i) (hL i) (side i))
    heq t u hpoint
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
theorem qY6
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Finite ι] [DecidableEq ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 V3 B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional)
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hi₀ : cut i₀ ⊆ R) (hi₁ : cut i₁ ⊆ R) :
    B ∩ (⋃ i, cut i) = cut i₀ ∪ cut i₁ := by
  classical
  obtain ⟨owner,_,hconn,_,ae0⟩ := qX5
    K hK g hgi ht ht4 D cut rim j8 hsub lW hdis aar hB hR oL hcomp l7
  obtain ⟨x,hx⟩ := hconn.nonempty
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  have htwo (i : ι) (hi : cut i ⊆ R) : i = i₀ ∨ i = i₁ := by
    have ha := ((ae0 z).2 i₀).mp hi₀
    have hb := ((ae0 z).2 i₁).mp hi₁
    have hc := ((ae0 z).2 i).mp hi
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> grind
  ext x
  constructor
  · rintro ⟨hxB,hxC⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxC
    rcases htwo i (oL i ⟨x,hxB,hi⟩) with he | he
    · exact Or.inl (he ▸ hi)
    · exact Or.inr (he ▸ hi)
  · intro hx
    rcases hx with hx | hx
    · exact ⟨hB.1 (hi₀ hx),mem_iUnion.mpr ⟨i₀,hx⟩⟩
    · exact ⟨hB.1 (hi₁ hx),mem_iUnion.mpr ⟨i₁,hx⟩⟩
theorem aaWy
    {E ι : Type*} [Qb E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (cut : ι → Set E) (i₀ i₁ : ι)
    (kS : B ∩ (⋃ i, cut i) = cut i₀ ∪ cut i₁)
    (h₀ : ∀ x, (H x : E) ∈ cut i₀ ↔ (x : E × ℝ).2 = 0)
    (h₁ : ∀ x, (H x : E) ∈ cut i₁ ↔ (x : E × ℝ).2 = 1) :
    Disjoint (akL H) (⋃ i, cut i) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact disjoint_left.mp (aaWd H h₀ h₁) hx
    (kS.subset ⟨bul H hx,hy⟩)
theorem aaWz
    {E X ι : Type*} [Qc E] [Qe ℝ E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hBsub : B ⊆ convexHull ℝ (t : Set E))
    (cut : ι → Set E) (j8 : (⋃ i, cut i) ⊆ convexHull ℝ (t : Set E))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    (kO : Disjoint (akL H) (⋃ i, cut i)) :
    Disjoint (akL H) (g ⁻¹' S) := by
  apply disjoint_left.mpr
  intro x hx hxS
  exact disjoint_left.mp kO hx ((c40 K g hgi ht j8 aar
    (hBsub (bul H hx))).mpr hxS)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem aaWW {E : Type*} [Qb E] (A : Set E)
    (x : (A ×ˢ I : Set (E × ℝ))) :
    a56 A (dtS A x) = dtS A (a56 A x) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change 1/4+(1-(x : E × ℝ).2)/2 = 1-(1/4+(x : E × ℝ).2/2)
    ring
theorem qY8
    {E : Type*} [Qb E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hC : ∀ x, (C x : E) = H (a56 A x)) (x : akL H) :
    (beA C x : E) =
      beA H ⟨x,bul H x.property⟩ := by
  let y := C.symm x
  have hx : (x : E) = H (a56 A y) := by
    simpa only [y,C.apply_symm_apply] using hC y
  have hsource : H.symm ⟨x,bul H x.property⟩ = a56 A y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  change (C (dtS A y) : E) =
    H (dtS A (H.symm ⟨x,bul H x.property⟩))
  rw [hC,aaWW,hsource]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set
namespace IsCoveringMap
theorem ab8Q
    {X Y : Type*} [Qb X] [Qb Y]
    [T2Space X] [CompactSpace X] [T2Space Y]
    {c : C(X, unitInterval × Y)} (hc : IsCoveringMap c) (theta : Y) :
    ∃ (n : ℕ) (arc : Fin n → C(unitInterval, X)),
      (∀ i, Topology.IsEmbedding (arc i)) ∧
      Pairwise (fun i j => Disjoint (range (arc i)) (range (arc j))) ∧
      (⋃ i, range (arc i)) = {x | (c x).2 = theta} ∧
      (∀ i t, c (arc i t) = (t, theta)) ∧
      ∀ i t, (c (arc i t)).1 = 0 ∨ (c (arc i t)).1 = 1 ↔ t = 0 ∨ t = 1 := by
  classical
  let B : Set X := c ⁻¹' {(0, theta)}
  have hB : Qd B := (isClosed_singleton.preimage c.continuous).isCompact
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let : DiscreteTopology B := (hc (0, theta)).discreteTopology_fiber
  let : Finite B := finite_of_compact_of_discrete
  let : Fintype B := Fintype.ofFinite B
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let base : C(unitInterval, unitInterval × Y) :=
    ⟨fun t => (t, theta), continuous_id.prodMk continuous_const⟩
  have hex (x : B) := hc.existsUnique_continuousMap_lifts base 0 x x.property
  choose lift hlift hunique using hex
  have jU (x : B) (t : unitInterval) : c (lift x t) = (t, theta) :=
    congr_fun (hlift x).2 t
  have aQ8 (x : B) : Topology.IsEmbedding (lift x) := by
    apply (lift x).continuous.isClosedEmbedding ?_ |>.isEmbedding
    intro s t hst
    have h := congrArg (fun z : X => (c z).1) hst
    simpa only [jU] using h
  have hdis : Pairwise (fun x y : B => Disjoint (range (lift x)) (range (lift y))) := by
    intro x y hxy
    apply disjoint_left.mpr
    rintro z ⟨s, rfl⟩ ⟨t, hst⟩
    have hts : t = s := by
      have h := congrArg (fun z : X => (c z).1) hst
      simpa only [jU] using h
    subst t
    have heq := hc.eq_of_comp_eq (lift y).continuous (lift x).continuous
      ((hlift y).2.trans (hlift x).2.symm) s hst
    apply hxy
    apply Subtype.ext
    exact ((hlift x).1).symm.trans ((congr_fun heq 0).symm.trans (hlift y).1)
  have oL : (⋃ x : B, range (lift x)) = {x | (c x).2 = theta} := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, t, rfl⟩ := mem_iUnion.mp hx
      exact congrArg Prod.snd (jU z t)
    · intro hx
      obtain ⟨L, hL, _⟩ := hc.existsUnique_continuousMap_lifts base (c x).1 x
        (Prod.ext rfl hx)
      have hzero : L 0 ∈ B := congr_fun hL.2 0
      let z : B := ⟨L 0, hzero⟩
      have heq : L = lift z := hunique z L ⟨rfl, hL.2⟩
      exact mem_iUnion.mpr ⟨z, (c x).1, by rw [← heq]; exact hL.1⟩
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B, fun i => lift (e.symm i),
    fun i => aQ8 _, fun i j hij => hdis (fun h => hij (e.symm.injective h)), ?_,
    fun i t => jU _ t, ?_⟩
  · rw [← oL]
    apply le_antisymm
    · exact iUnion_mono' (fun i => ⟨e.symm i, subset_rfl⟩)
    · intro x hx
      obtain ⟨z, hz⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e z, by simpa only [e.symm_apply_apply] using hz⟩
  · intro i t
    rw [jU]
end IsCoveringMap
namespace PoincareMT.aY
open Geometry wZ
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Ann" => m9 8 1
local notation "C" => axd
theorem ab85 (z : Circle) :
    fF (fun t : ℝ => aen 8 (by norm_num) (z, 2 * t - 1))
      (Icc (0 : ℝ) 1) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let s : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 z
  have hs : s ∈ Icc (0 : ℝ) (4 * 8) := by
    have h := (AddCircle.equivIco (4 * (8 : ℝ)) 0 z).property
    exact ⟨h.1, by dsimp [s]; linarith [h.2]⟩
  have hsz : (s : Circle) = z := AddCircle.coe_equivIco
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 (show (0 : ℝ) < 1 by norm_num)
  let A : ℝ →ᴬ[ℝ] (ℝ × ℝ) := (ContinuousAffineMap.const ℝ ℝ s).prod
    ((2 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1)
  have hA : fF A (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hKI, K.wY A⟩
  have h := (cpr
    (L := 8) (d := 1) (by norm_num) (by norm_num)).comp hA (by
      intro t ht
      change (s, 2 * t - 1) ∈ rectangle (4 * 8) 1
      exact ⟨hs, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
  apply h.congr
  intro t ht
  change aRz 8 (s, 2 * t - 1) = _
  rw [← hsz]
  exact (bBr (L := 8) (t := 2 * t - 1) (s := s)
    (by norm_num) (by
      have hh : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith) hs).symm
theorem ab86 (D : Ann ≃ₜ Ann) (hD : D.f8) (z : Ann) :
    D z ∈ bpH ↔ z ∈ bpH := by
  have lW (x : Ann) : x ∈ bpH ↔ (x : ℝ × ℝ) ∈ frontier Ann := by
    rw [bpH, mem_union, beC, beC]
    rw [dhg (by norm_num) (by norm_num) x.property]
    change depth 8 (x : ℝ × ℝ) = -1 ∨ depth 8 (x : ℝ × ℝ) = 1 ↔
      |depth 8 (x : ℝ × ℝ)| = 1
    exact or_comm.trans (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).symm
  rw [lW, lW, mem_frontier_iff_notMem_interior (D z).property,
    mem_frontier_iff_notMem_interior z.property, hD.mem_interior_iff rfl]
theorem ab87
    (D : Ann ≃ₜ Ann) (hD : D.f8) (g : C(Circle, C0)) (hg : IsCoveringMap g)
    (c : C(Ann, unitInterval × C0))
    (oA : ∀ x : Ann, (c x).2 = g ((C).symm (D x)).2) (xi : C0) :
    ∃ (n : ℕ) (arc : Fin n → C(unitInterval, Ann)) (a : Fin n → ℝ → ℝ × ℝ),
      (∀ i, Topology.IsEmbedding (arc i)) ∧
      (∀ i, fF (a i) (Icc (0 : ℝ) 1)) ∧
      (∀ i (t : unitInterval), a i t = (arc i t : ℝ × ℝ)) ∧
      Pairwise (fun i k => Disjoint (range (arc i)) (range (arc k))) ∧
      (⋃ i, range (arc i)) = {x | (c x).2 = xi} ∧
      ∀ i t, arc i t ∈ bpH ↔ t = 0 ∨ t = 1 := by
  classical
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let B : Set Circle := g ⁻¹' {xi}
  let : CompactSpace B := isCompact_iff_compactSpace.mp
    ((isClosed_singleton.preimage g.continuous).isCompact)
  let : DiscreteTopology B := (hg xi).discreteTopology_fiber
  let : Finite B := finite_of_compact_of_discrete
  let : Fintype B := Fintype.ofFinite B
  let arc (z : B) : C(unitInterval, Ann) :=
    ⟨fun t => D.symm ((C) (t, z)), by fun_prop⟩
  obtain ⟨fD, hfD, kqn⟩ := hD.symm
  let a (z : B) : ℝ → ℝ × ℝ :=
    fun t => fD (aen 8 (by norm_num) ((z : Circle), 2 * t - 1))
  have hav (z : B) (t : unitInterval) : a z t = (arc z t : ℝ × ℝ) := by
    change fD (aen 8 (by norm_num) ((z : Circle), 2 * (t : ℝ) - 1)) = _
    have h := (kqn ((C) (t, z))).symm
    rw [cWT] at h
    change fD _ = (D.symm ((C) (t, z)) : ℝ × ℝ)
    rw [cWT]
    exact h
  have ha (z : B) : fF (a z) (Icc (0 : ℝ) 1) := by
    apply hfD.comp (ab85 z)
    intro t ht
    exact (bYZ (⟨t, ht⟩, z)).property
  have hi (z : B) : Topology.IsEmbedding (arc z) := by
    apply (arc z).continuous.isClosedEmbedding ?_ |>.isEmbedding
    intro s t hst
    exact congrArg Prod.fst ((C).injective (D.symm.injective hst))
  have hdis : Pairwise (fun z w : B => Disjoint (range (arc z)) (range (arc w))) := by
    intro z w hzw
    apply disjoint_left.mpr
    rintro x ⟨s, rfl⟩ ⟨t, heq⟩
    exact hzw (Subtype.ext (congrArg Prod.snd ((C).injective (D.symm.injective heq))).symm)
  have oL : (⋃ z : B, range (arc z)) = {x | (c x).2 = xi} := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, t, rfl⟩ := mem_iUnion.mp hx
      change (c (arc z t)).2 = xi
      rw [oA]
      change g ((C).symm (D (D.symm ((C) (t, z))))).2 = xi
      rw [D.apply_symm_apply, Homeomorph.symm_apply_apply]
      exact z.property
    · intro hx
      let z : B := ⟨((C).symm (D x)).2, (oA x).symm.trans hx⟩
      refine mem_iUnion.mpr ⟨z, ((C).symm (D x)).1, ?_⟩
      change D.symm ((C) ((C).symm (D x))) = x
      rw [Homeomorph.apply_symm_apply, D.symm_apply_apply]
  have hmark (z : B) (t : unitInterval) : arc z t ∈ bpH ↔ t = 0 ∨ t = 1 := by
    change D.symm ((C) (t, z)) ∈ bpH ↔ _
    rw [ab86 D.symm hD.symm, roG]
  let e := Fintype.equivFin B
  refine ⟨Fintype.card B, fun i => arc (e.symm i), fun i => a (e.symm i),
    fun i => hi _, fun i => ha _, fun i => hav _,
    fun i k hik => hdis (fun h => hik (e.symm.injective h)), ?_, fun i => hmark _⟩
  rw [← oL]
  apply le_antisymm
  · exact iUnion_mono' (fun i => ⟨e.symm i, subset_rfl⟩)
  · intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e z, by simpa only [e.symm_apply_apply] using hz⟩
end PoincareMT.aY.dO
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
local notation "C" => dO.axd
theorem ab88
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j : ℝ × ℝ → X0} (hj : e5 e j Ann)
    {theta : C0} {cut alpha beta : ℝ}
    (j8 : cut < alpha) (hab : alpha < beta) (aam : beta < cut + p)
    (zW : ∀ z : Ann, (Q0 (q5 phi (j z))).1.2 = theta)
    (f : C(Ann, unitInterval × C0)) (label : Bool → Bool)
    (hf : ∀ z : Ann, (f z).2 = (Q0 (q5 phi (j z))).1.1)
    (hnormal : ∀ z : Ann, (((beta - alpha) * ((f z).1 : ℝ) + alpha : ℝ) : C0) =
      (Q0 (q5 phi (j z))).2)
    (ae0 : ∀ side z, (f (dO.ab3 side z)).1 =
      if label side then 1 else 0)
    (g : C(Circle, C0))
    (hg : ∀ z, g z = (Q0 (q5 phi
      (j (dO.ab3 false z)))).1.1)
    (hgc : IsCoveringMap g) (cdu : Circle ≃ₜ Circle)
    (L : (ContinuousMap.id Circle).Homotopy (cdu : C(Circle, Circle)))
    (hlift : ∀ t z, g (L (t, z)) = (f ((C) (t, z))).2) :
    let u : C(Ann, X0) := ⟨fun z => q5 phi (j z),
      (q5 phi).continuous.comp hj.continuousOn.domRestrict⟩
    ∃ aeY ∈ ({alpha, beta} : Set ℝ), ∃ awi ∈ ({alpha, beta} : Set ℝ),
      ∃ c : C(Ann, unitInterval × C0), IsCoveringMap c ∧
        ∃ q : ℝ × ℝ → X0, e5 d q Ann ∧
          (∀ z : Ann, q z = bw4 aeY awi theta (c z)) ∧
          Nonempty (u.HomotopyRel
            ((bw4 aeY awi theta).comp c) dO.bpH) ∧
          ∃ D : Ann ≃ₜ Ann, D.f8 ∧
            ∀ z : Ann, (c z).2 = g ((C).symm (D z)).2 := by
  intro u
  have lW (side : Bool) (z : Circle) :
      (Q0 (q5 phi (j (dO.ab3 side z)))).2 =
        ((if label side then beta else alpha : ℝ) : C0) := by
    rw [← hnormal, ae0]
    cases label side <;> simp
  have hcover : IsCoveringMap (fun z : Circle =>
      (Q0 (q5 phi (j (dO.ab3 false z)))).1.1) := by
    convert hgc using 1
    funext z
    exact (hg z).symm
  have j4 (z : Circle) :
      (Q0 (q5 phi
        (j (dO.ab3 false (cdu z))))).1.1 =
      (Q0 (q5 phi (j (dO.ab3 true z)))).1.1 := by
    have h := hlift 1 z
    rw [L.apply_one, dO.dJ6, hg, hf] at h
    exact h
  obtain ⟨A, hA, hA0, hA1⟩ := ab8U
    hd jw hj zW (lW false) hcover cdu L j4
  by_cases aap : label false = label true
  · let delta : ℝ := if label false then beta else alpha
    have hdelta : delta ∈ ({alpha, beta} : Set ℝ) := by
      dsimp [delta]
      cases label false <;> simp
    let f' : C(Ann, unitInterval × C0) :=
      ⟨fun z => (((C).symm z).1, (f z).2), by fun_prop⟩
    have mu1 (side : Bool) (z : Circle) :
        (f' (dO.ab3 side z)).1 = if side then 1 else 0 := by
      cases side
      · change ((C).symm (dO.ab3 false z)).1 = 0
        rw [← dO.dtM, Homeomorph.symm_apply_apply]
      · change ((C).symm (dO.ab3 true z)).1 = 1
        rw [← dO.dJ6, Homeomorph.symm_apply_apply]
    obtain ⟨D, hD, c, hc, hcf, ⟨Hc⟩⟩ :=
      dO.rtp f' g hgc cdu L hlift
        mu1 A hA hA0 hA1
    obtain ⟨q, hq, abR⟩ := nbv
      (alpha := delta) (beta := delta) hd jw hj (fun z => zW _) (lW false) D hD
    have cfz (z : Ann) : q z = bw4 delta delta theta (c z) := by
      rw [abR, hcf]
      simp only [bw4, ContinuousMap.coe_mk, hg]
    have hstart : (bw4 delta delta theta).comp f' =
        (cp6 delta).comp u := by
      apply ContinuousMap.ext
      intro z
      apply (Q0).injective
      rw [ContinuousMap.comp_apply, c52,
        ContinuousMap.comp_apply, gdb]
      change (((f z).2, theta), (((delta - delta) * _ + delta : ℝ) : C0)) =
        ((Q0 (q5 phi (j z))).1, (delta : C0))
      simp only [sub_self, zero_mul, zero_add]
      exact Prod.ext (Prod.ext (hf z) (zW z).symm) rfl
    have ab89 : delta ∈ Icc alpha beta := by
      rcases hdelta with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
    have abC (z : Ann) : (Q0 (u z)).2 ∈ AddCircle.nV p alpha beta := by
      change (Q0 (q5 phi (j z))).2 ∈ _
      rw [← hnormal]
      exact ⟨(beta - alpha) * ((f z).1 : ℝ) + alpha,
        ⟨by nlinarith [(f z).1.property.1], by nlinarith [(f z).1.property.2]⟩, rfl⟩
    obtain ⟨_, T, _, _, _⟩ := jw.ab7r
      hd j8 aam ab89 j hj abC (fun side z => by
        rw [lW]
        have agN : label side = label false := by cases side; rfl; exact aap.symm
        rw [agN])
    refine ⟨delta, hdelta, delta, hdelta, c, hc, q, hq, cfz,
      ⟨T.trans ((rs6 Hc theta delta delta).cast hstart rfl)⟩,
      D, hD, ?_⟩
    intro z
    rw [hcf]
  · obtain ⟨D, hD, c, hc, hcf, ⟨Hc⟩⟩ :=
      dO.ab9a f g hgc cdu L hlift
        label aap ae0 A hA hA0 hA1
    obtain ⟨q, hq, abR⟩ := ab9b
      hd jw hj (label false) (fun z => zW _) (lW false) D hD
    have cfz (z : Ann) : q z = bw4 alpha beta theta (c z) := by
      rw [abR, hcf]
      simp only [bw4, ContinuousMap.coe_mk,
        dO.gYp, Homeomorph.prodCongr, hg]
      cases label false <;> rfl
    have hstart : (bw4 alpha beta theta).comp f = u := by
      apply ContinuousMap.ext
      intro z
      apply (Q0).injective
      rw [ContinuousMap.comp_apply, c52]
      exact Prod.ext (Prod.ext (hf z) (zW z).symm) (hnormal z)
    refine ⟨alpha, by simp, beta, by simp, c, hc, q, hq, cfz,
      ⟨(rs6 Hc theta alpha beta).cast hstart rfl⟩,
      D, hD, ?_⟩
    intro z
    rw [hcf]
    rfl
theorem ab7b
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi psi : C(H0, H0))
    (aad : aa8 e d (acD (Fin 0) (Fin 3) L0 psi))
    {R A : Set X0} (heR : j3 e R) (hA : IsCompact A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q5 psi x = q5 phi x)
    {theta other : C0} (hne : theta ≠ other)
    (hreg : bEk e R phi theta)
    {a b : ℝ}
    (hN : j3 e (R ∩ wM psi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (R ∩ wM psi ⁻¹' AddCircle.nV p a b) =
      ((R ∩ wM psi ⁻¹' AddCircle.nV p a b) ∩ frontier R) ∪
        ((R ∩ wM psi ⁻¹' {theta}) ∪
          (R ∩ wM psi ⁻¹' {other})))
    (hcover : IsCoveringMap (bnJ phi (frontier R) theta))
    {S : Set X0} (hS : S ⊆ R ∩ wM psi ⁻¹' {theta})
    (xO : ∀ x ∈ S, connectedComponentIn
      (R ∩ wM psi ⁻¹' {theta}) x = S)
    (H : Ann ≃ₜ S) (j : ℝ × ℝ → X0) (hj : e5 e j Ann)
    (hJ : ∀ z : Ann, j z = (H z : X0))
    (hmark : ∀ z : Ann, depth 8 (z : ℝ × ℝ) = -1 ∨ depth 8 (z : ℝ × ℝ) = 1 ↔
      (H z : X0) ∈ frontier R)
    {cut alpha beta : ℝ} (aal : cut < alpha) (e5c : alpha < beta)
    (aam : beta < cut + p)
    (hR : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta)
    (bex : frontier R ⊆ rG psi ⁻¹' {(alpha : C0), (beta : C0)}) :
    let u : C(Ann, X0) := ⟨fun z => q5 psi (j z),
      (q5 psi).continuous.comp hj.continuousOn.domRestrict⟩
    ∃ aeY ∈ ({alpha, beta} : Set ℝ), ∃ awi ∈ ({alpha, beta} : Set ℝ),
      ∃ c : C(Ann, unitInterval × C0), IsCoveringMap c ∧
        ∃ q : ℝ × ℝ → X0, e5 d q Ann ∧
          (∀ z : Ann, q z = bw4 aeY awi theta (c z)) ∧
          Nonempty (u.HomotopyRel
            ((bw4 aeY awi theta).comp c) dO.bpH) ∧
          ∀ xi : C0, ∃ (n : ℕ) (arc : Fin n → C(unitInterval, Ann))
              (param : Fin n → ℝ → ℝ × ℝ),
            (∀ i, Topology.IsEmbedding (arc i)) ∧
            (∀ i, fF (param i) (Icc (0 : ℝ) 1)) ∧
            (∀ i (t : unitInterval), param i t = (arc i t : ℝ × ℝ)) ∧
            (∀ i, e5 e (j ∘ param i) (Icc (0 : ℝ) 1)) ∧
            Pairwise (fun i k => Disjoint (range (arc i)) (range (arc k))) ∧
            (⋃ i, range (arc i)) = {z | (c z).2 = xi} ∧
            ∀ i t, j (arc i t) ∈ frontier R ↔ t = 0 ∨ t = 1 := by
  intro u
  obtain ⟨f, label, g, hf, hnormal, ae0, hg, hgc, _, cdu, L, hlift⟩ :=
    ab80 e phi psi heR hA hAR nT hne hreg
      hN cW hcover hS xO H hmark aal e5c aam hR bex
  have zW (z : Ann) : (Q0 (q5 psi (j z))).1.2 = theta := by
    rw [hJ, ← bnI]
    exact (hS (H z).property).2
  have hf' (z : Ann) : (f z).2 = (Q0 (q5 psi (j z))).1.1 := by
    rw [hJ]
    exact hf z
  have hn' (z : Ann) : (((beta - alpha) * ((f z).1 : ℝ) + alpha : ℝ) : C0) =
      (Q0 (q5 psi (j z))).2 := by
    rw [hJ]
    exact hnormal z
  have hg' (z : Circle) : g z =
      (Q0 (q5 psi (j (dO.ab3 false z)))).1.1 := by
    rw [hJ]
    exact hg z
  obtain ⟨aeY, hd0, awi, hd1, c, hc, q, hq, abR, hhom, D, hD, hcf⟩ :=
    ab88 hd aad hj aal e5c aam
      zW f label hf' hn' (fun side z => congrArg Prod.fst (ae0 side z))
      g hg' hgc cdu L hlift
  refine ⟨aeY, hd0, awi, hd1, c, hc, q, hq, abR, hhom, ?_⟩
  intro xi
  obtain ⟨n, arc, param, hi, hPL, u7, hdis, oL, rP⟩ :=
    dO.ab87 D hD g hgc c hcf xi
  refine ⟨n, arc, param, hi, hPL, u7, ?_, hdis, oL, ?_⟩
  · intro i
    obtain ⟨K, hK, hKs, _⟩ := hPL i
    have hmap : MapsTo (param i) K.space Ann := by
      intro t ht
      rw [u7 i ⟨t, hKs.subset ht⟩]
      exact (arc i ⟨t, hKs.subset ht⟩).property
    have h := hj.afH K hK
      (show fF (param i) K.space from hKs.symm ▸ hPL i) hmap
    simpa only [hKs] using h
  · intro i t
    rw [hJ, ← hmark]
    have lW : arc i t ∈ dO.bpH ↔
        depth 8 (arc i t : ℝ × ℝ) = -1 ∨ depth 8 (arc i t : ℝ × ℝ) = 1 := by
      rw [dO.bpH, mem_union, dO.beC, dO.beC]
      rfl
    exact lW.symm.trans (rP i t)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
theorem rsY
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {j q : ℝ × ℝ → X0} (hj : e5 e j Ann)
    (hq : e5 d q Ann)
    {v : C(Ann, X0)} (hv : ∀ z : Ann, q z = v z)
    (zW : ∀ z : Ann, (Q0 (v z)).1.2 =
      (Q0 (q5 phi (j z))).1.2)
    (H : (⟨fun z : Ann => q5 phi (j z),
      (q5 phi).continuous.comp hj.continuousOn.domRestrict⟩ :
      C(Ann, X0)).HomotopyRel v dO.bpH) :
    ∃ w : ℝ × ℝ → V3, fF w Ann ∧
      (∀ z : Ann, w z 1 = 0) ∧
      (∀ z : Ann, z ∈ dO.bpH → w z = 0) ∧
      ∀ z : Ann, aOP
        (w z, q5 phi (j z)) = q z := by
  classical
  let P : C(X0, C0 × C0) := ⟨fun x => ((Q0 x).1.1, (Q0 x).2), by fun_prop⟩
  obtain ⟨W, hW, aRb⟩ := buA.naw p
    (H.compContinuousMap P)
  let w : ℝ × ℝ → V3 := fun x =>
    if hx : x ∈ Ann then ![(W ⟨x, hx⟩).1, 0, (W ⟨x, hx⟩).2] else 0
  have a94 (z : Ann) : w z = ![(W z).1, 0, (W z).2] := by
    simp only [w, dif_pos z.property]
  have hwc : ContinuousOn w Ann := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : Continuous (fun z : Ann => ![(W z).1, (0 : ℝ), (W z).2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact W.continuous.fst
      · exact continuous_const
      · exact W.continuous.snd
    exact h.congr (fun z => (a94 z).symm)
  have bWy (z : Ann) : aOP
      (w z, q5 phi (j z)) = q z := by
    apply (Q0).injective
    rw [c5Y, hv, a94]
    have hsum :
        ((Q0 (q5 phi (j z))).1.1 + ((W z).1 : C0),
          (Q0 (q5 phi (j z))).2 + ((W z).2 : C0)) =
        ((Q0 (v z)).1.1, (Q0 (v z)).2) := by
      have h := hW z
      change buA.quotientMap p (W z) =
        ((Q0 (v z)).1.1, (Q0 (v z)).2) -
          ((Q0 (q5 phi (j z))).1.1,
            (Q0 (q5 phi (j z))).2) at h
      change ((Q0 (q5 phi (j z))).1.1,
        (Q0 (q5 phi (j z))).2) +
        buA.quotientMap p (W z) = _
      rw [h]
      abel
    change (((Q0 (q5 phi (j z))).1.1 + ((W z).1 : C0),
      (Q0 (q5 phi (j z))).1.2 + ((0 : ℝ) : C0)),
      (Q0 (q5 phi (j z))).2 + ((W z).2 : C0)) = _
    have fO := congrArg (fun x : C0 × C0 => x.1) hsum
    have hlast := congrArg (fun x : C0 × C0 => x.2) hsum
    have agG : (Q0 (q5 phi (j z))).1.2 + ((0 : ℝ) : C0) =
        (Q0 (v z)).1.2 := by simpa using (zW z).symm
    exact Prod.ext (Prod.ext fO agG) hlast
  obtain ⟨K, hK, hKs⟩ := _root_.dO.c4T
    (by norm_num : (0 : ℝ) < 1) (by norm_num : 4 * (1 : ℝ) < 8)
  have hjK : e5 e j K.space := by simpa only [hKs] using hj
  have hqK : e5 d q K.space := by simpa only [hKs] using hq
  have blT := hd.i0e K hK
    (jw.cWY K hK hjK) hqK w
    (by simpa only [hKs] using hwc)
    (fun x hx => bWy ⟨x, hKs.subset hx⟩)
  refine ⟨w, by simpa only [hKs] using blT, ?_, ?_, bWy⟩
  · intro z
    rw [a94]
    rfl
  · intro z hz
    rw [a94, aRb z hz]
    ext i
    fin_cases i <;> rfl
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "Cube" => closedBall (0 : V3) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem adW.ab5B
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {P : Set X0}
    (ball : adW e P (frontier P))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (aCm : C(frontier P, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)))
    (hvalue : ∀ x : frontier P, Q0 (q5 phi x) =
      (((((aCm x : E3).1.1) : C0), (((aCm x : E3).1.2) : C0)),
        (((aCm x : E3).2) : C0)))
    (hc : IsCoveringMap aCm) :
    ∃ (H : ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ≃ₜ P) (f : E3 → X0),
      e5 e f ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta) ∧
      (∀ z : ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta), f z = (H z : X0)) ∧
      (∀ z : ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta),
        f z ∈ frontier P ↔ (z : E3) ∈ frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)) ∧
      ∀ x : frontier P,
        (H.symm ⟨x, ball.aoY x.property⟩ : E3) = (aCm x : E3) := by
  classical
  let Box : Set E3 := (Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta
  let rb : Sphere ≃ₜ frontier P :=
    ball.parametrization.aqz sphere_subset_closedBall ball.aoY
      (fun x => (ball.aBy x).symm)
  have hrb (z : Sphere) : ball.map z = (rb z : X0) :=
    ball.map_eq ⟨z, sphere_subset_closedBall z.property⟩
  let : SimplyConnectedSpace Sphere := ftt.1
  let : SimplyConnectedSpace (frontier P) := rb.symm.toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace (frontier Box) :=
    ab5C huv hab aal
  let x0 : frontier P := rb ⟨fun _ => 1, by simp⟩
  have hsurj : Function.Surjective (FundamentalGroup.map
      ⟨aCm, hc.continuous⟩ x0) := by
    intro g
    exact ⟨1, Subsingleton.elim _ _⟩
  let G : frontier P ≃ₜ frontier Box := hc.rsk x0 hsurj
  have hG (x : frontier P) : G x = aCm x := rfl
  let HB : Sphere ≃ₜ frontier Box := rb.trans G
  let lift (z : V3) : E3 := if hz : z ∈ Sphere then HB ⟨z, hz⟩ else 0
  have hlift (z : Sphere) : lift z = (HB z : E3) := by
    simp only [lift, dif_pos z.property]
  have hcont : ContinuousOn lift Sphere := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp HB.continuous).congr (fun z => (hlift z).symm)
  have hclosed : IsClosed Box := (isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc
  have agg : MapsTo lift Sphere Box := by
    intro z hz
    rw [hlift ⟨z, hz⟩]
    exact hclosed.frontier_subset (HB ⟨z, hz⟩).property
  obtain ⟨J, hJ, hJS⟩ := a2d (ι := Fin 3)
  have hsource : e5 e ball.map J.space :=
    ball.afd.restrict_finite J hJ (hJS.subset.trans sphere_subset_closedBall)
  have hfinite : fF lift Sphere := by
    have h := jw.rsl hd J hJ ball.map hsource
      huv hab aal apq kJ fO lift
      (hcont.mono hJS.subset) (fun z hz => agg (hJS.subset hz)) (by
        intro z hz
        have hzs : z ∈ Sphere := hJS.subset hz
        rw [hlift ⟨z, hzs⟩, hrb ⟨z, hzs⟩]
        exact hvalue (rb ⟨z, hzs⟩))
    exact hJS ▸ h
  let q (z : E3) : V3 := if hz : z ∈ frontier Box then HB.symm ⟨z, hz⟩ else 0
  have hq (z : frontier Box) : q z = (HB.symm z : V3) := by
    simp only [q, dif_pos z.property]
  have hleft : LeftInvOn q lift Sphere := by
    intro z hz
    rw [hlift ⟨z, hz⟩, hq (HB ⟨z, hz⟩), HB.symm_apply_apply]
  have himage : lift '' Sphere = frontier Box := by
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [hlift ⟨z, hz⟩]
      exact (HB ⟨z, hz⟩).property
    · intro z hz
      refine ⟨HB.symm ⟨z, hz⟩, (HB.symm ⟨z, hz⟩).property, ?_⟩
      rw [hlift, HB.apply_symm_apply]
  have akv : fF q (frontier Box) := himage ▸ hfinite.inverse hleft
  have dYr : MapsTo q (frontier Box) Cube := by
    intro z hz
    rw [hq ⟨z, hz⟩]
    exact sphere_subset_closedBall (HB.symm ⟨z, hz⟩).property
  have ab5D := akv
  obtain ⟨K, hK, hKB, _⟩ := ab5D
  let fbd : E3 → X0 := ball.map ∘ q
  have mFL : e5 e fbd (frontier Box) := by
    have h := ball.afd.afH K hK
      (hKB.symm ▸ akv) (fun z hz => dYr (hKB.subset hz))
    exact hKB ▸ h
  have rsm (z : frontier Box) : (G.symm z : X0) = fbd z := by
    change (G.symm z : X0) = ball.map (q z)
    rw [hq z, hrb]
    change (G.symm z : X0) = (rb (rb.symm (G.symm z)) : X0)
    rw [rb.apply_symm_apply]
  have hpair := ((aa2 huv).prod
    (aa2 hab)).prod (aa2 aal)
  have cW := hpair.aGR rfl
  rw [← cW] at hpair
  obtain ⟨H, f, hf, aeh, ab5E, hmem⟩ := ball.m8i
    jw.bh2.compatible hpair K hK hKB G.symm fbd mFL rsm
  refine ⟨H, f, hf, aeh, hmem, ?_⟩
  intro x
  have hz := (aCm x).property
  have yI : H ⟨aCm x, hclosed.frontier_subset hz⟩ =
      ⟨x, ball.aoY x.property⟩ := by
    apply Subtype.ext
    rw [← aeh, ab5E hz, ← rsm]
    change (G.symm (G x) : X0) = (x : X0)
    rw [G.symm_apply_apply]
  exact congrArg Subtype.val (H.symm_apply_eq.mpr yI.symm)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
local notation "Ann" => m9 8 1
theorem abWo
    {α β : Type*}
    {e : α → Qa X V3} {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hN : j3 e (wQ phi a b))
    (hinj : ∀ x : wQ phi a b, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(wQ phi a b, X)) x))
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (A : ∀ theta ∈ ({(a : C), (b : C)} : Set C), Ann ≃ₜ v7 phi theta)
    (qA : ∀ theta ∈ ({(a : C), (b : C)} : Set C), (ℝ × ℝ) → X)
    (hqA : ∀ theta lX, e5 e (qA theta lX) Ann)
    (hA : ∀ theta lX (z : Ann), (A theta lX z : X) = qA theta lX z)
    (E : frontier (wQ phi a b) ≃ₜ frontier (wQ (ContinuousMap.id H) a b))
    (hfix : ∀ x : frontier (wQ phi a b), (x : X) ∈ frontier R → (E x : X) = x)
    (zW : ∀ theta lX (x : frontier (wQ phi a b))
      (hx : (x : X) ∈ v7 phi theta),
      (E x : X) = (bw2 theta ((A theta lX).symm ⟨x, hx⟩) : X))
    (G : (phi.comp (b77 phi a b)).HomotopyRel
      ((b77 (ContinuousMap.id H) a b).comp ⟨E, E.continuous⟩)
      {x | (x : X) ∈ frontier R}) :
    ∃ (q : (V2 × ℝ) → X) (j : V2 → X),
      e5 e q (Q ×ˢ I) ∧
      (∀ z : Q ×ˢ I, (eEs hab (by linarith) E z : X) = q z) ∧
      e5 e j D ∧ Topology.IsEmbedding (fun z : D => j z) ∧
      MapsTo j D (wQ phi a b) ∧
      (∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q) ∧
      ∀ z : Q, j z = (d0e
        (eEs hab (by linarith) E) z : X) := by
  let : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
    (aHc (Fin 2))).isEmbedding.t2Space
  have tO : b < a + p := by linarith
  obtain ⟨q, hq, hcq⟩ := abV9
    hd phi jw F ha hab hb cW A qA hqA hA E hfix zW
  obtain ⟨j, rim, hj, hji, hjN, blP, _, aze⟩ :=
    abWa e phi F hab tO hN hinj E G
  obtain ⟨j', hj', hi', hmap', a3J, b3k⟩ :=
    abV1 hN
      (bRh phi a b) (eEs hab tO E)
      (gXL E) q hq hcq j hj hji hjN rim blP aze
  exact ⟨q, j', hq, hcq, hj', hi', hmap', a3J, b3k⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acu6
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R F : Set X}
    (hR : Qd R) (he : j3 e R)
    (hF : F ⊆ frontier R) (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (J K : SimplicialComplex ℝ P2) (hJ : J.faces.Finite) (hK : K.faces.Finite)
    {T₀ Q₀ H₀ Q₁ H₁ C D D₀ E₀ U₀ V₀ D₁ E₁ U₁ V₁ : Set P2}
    (hT₀ : c8 P2 T₀ Q₀)
    (hQ₀ : IsClosed Q₀) (hH₀ : IsClosed H₀) (hQH₀ : Disjoint Q₀ H₀)
    (hQ₁ : IsClosed Q₁) (hH₁ : IsClosed H₁) (hQH₁ : Disjoint Q₁ H₁)
    (cL5 : Q₀ ∪ H₀ ⊆ J.space) (c59 : Q₁ ∪ H₁ ⊆ K.space)
    (hD₀ : c8 P2 D₀ (U₀ ∪ C))
    (hE₀ : c8 P2 E₀ (C ∪ V₀))
    (hU₀ : c8 ℝ U₀ (U₀ ∩ C))
    (cww : D₀ ∩ Q₀ = U₀) (i2I : E₀ ∩ Q₀ = V₀)
    (a5N : D₀ ∪ E₀ = T₀) (cLX : D₀ ∩ E₀ = C)
    (hD₁ : c8 P2 D₁ (U₁ ∪ D))
    (hE₁ : c8 P2 E₁ (D ∪ V₁))
    (egS : D₁ ∩ Q₁ = U₁) (a8F : K.space ⊆ D₁ ∪ E₁)
    (c4M : D₁ ∩ E₁ = D)
    (e1B : J.space ⊆ T₀) (dIn : D₀ ⊆ J.space) (cL2 : D₁ ⊆ K.space)
    (dIo : Disjoint D₀ H₀) (dtI : Disjoint D₁ H₁)
    (bqH : c8 ℝ C (C ∩ (Q₀ ∪ H₀)))
    {f₀ f₁ : P2 → X}
    (hf₀ : e5 e f₀ J.space) (hf₁ : e5 e f₁ K.space)
    (bQT : InjOn f₀ J.space) (bK5 : InjOn f₁ K.space)
    (b3l : MapsTo f₀ J.space R) (b7M : MapsTo f₁ K.space R)
    (hp₀ : ∀ x ∈ J.space, f₀ x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀)
    (hp₁ : ∀ x ∈ K.space, f₁ x ∈ frontier R ↔ x ∈ Q₁ ∪ H₁)
    (rBo : MapsTo f₀ (J.space ∩ Q₀) F) (acwB : MapsTo f₁ (K.space ∩ Q₁) F)
    (himage : f₀ '' C = f₁ '' D)
    (cL3 : ∀ x ∈ D₁, f₁ x ∈ f₀ '' J.space → x ∈ D)
    (hrest : IsClosed ((J.space ∩ f₀ ⁻¹' (f₁ '' K.space)) \ C))
    (fq : ∀ x ∈ J.space, f₀ x ∈ f₁ '' K.space → f₀ x ∈ frontier R →
      ∃ B : aes e (f₀ '' J.space) (f₁ '' K.space) (f₀ x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ J.space, f₀ x ∈ f₁ '' K.space → f₀ x ∈ interior R →
      Nonempty (aes e (f₀ '' J.space) (f₁ '' K.space) (f₀ x) false))
    (pieces : κ → Set P2) (hclosed : ∀ i, IsClosed (pieces i))
    (hdis : Pairwise (fun i j ↦ Disjoint (pieces i) (pieces j)))
    (aiE : ⋃ i, pieces i = J.space ∩ f₀ ⁻¹' (f₁ '' K.space))
    (hconn : ∀ i, IsConnected (pieces i)) :
    ∃ k : P2 → X, e5 e k J.space ∧
      IsEmbedding (fun x : J.space ↦ k x) ∧ MapsTo k J.space R ∧
      EqOn k f₀ (J.space ∩ H₀) ∧ MapsTo k (J.space ∩ Q₀) F ∧
      (∀ x ∈ J.space, k x ∈ frontier R ↔ x ∈ Q₀ ∪ H₀) ∧
      J.space ∩ k ⁻¹' (f₁ '' K.space) ⊆ J.space ∩ f₀ ⁻¹' (f₁ '' K.space) ∧
      EqOn k f₀ (J.space ∩ k ⁻¹' (f₁ '' K.space)) ∧
      Nat.card (ConnectedComponents (J.space ∩ k ⁻¹' (f₁ '' K.space) : Set P2)) <
        Nat.card (ConnectedComponents (J.space ∩ f₀ ⁻¹' (f₁ '' K.space) : Set P2)) ∧
      (∀ x ∈ J.space, k x ∈ f₁ '' K.space → k x ∈ frontier R →
        ∃ B : aes e (k '' J.space) (f₁ '' K.space) (k x) true,
          (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
          ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
      (∀ x ∈ J.space, k x ∈ f₁ '' K.space → k x ∈ interior R →
        Nonempty (aes e (k '' J.space) (f₁ '' K.space) (k x) false)) ∧
      ∃ W : Set X, IsOpen W ∧ (f₁ '' K.space) ∩ (k '' J.space) ⊆ W ∧
        ∀ z ∈ W, z ∈ k '' J.space ↔ z ∈ f₀ '' J.space := by
  have ksz : C ⊆ D₀ := subset_union_right.trans hD₀.1
  have rBp : D ⊆ D₁ := subset_union_right.trans hD₁.1
  have hCS : C ⊆ J.space := ksz.trans dIn
  have hDS : D ⊆ K.space := rBp.trans cL2
  obtain ⟨O, hO, hRO, hOF⟩ := q0K hF aRc
  have rBq : MapsTo f₀ D₀ O := by
    intro x hx
    apply hRO
    by_cases hb : f₀ x ∈ frontier R
    · apply Or.inr
      rcases (hp₀ x (dIn hx)).mp hb with hq | hh
      · exact rBo ⟨dIn hx, hq⟩
      · exact (disjoint_left.mp dIo hx hh).elim
    · exact Or.inl (by_contra fun hn ↦ hb ⟨subset_closure (b3l (dIn hx)), hn⟩)
  have hDO₁ : MapsTo f₁ D₁ O := by
    intro x hx
    apply hRO
    by_cases hb : f₁ x ∈ frontier R
    · apply Or.inr
      rcases (hp₁ x (cL2 hx)).mp hb with hq | hh
      · exact acwB ⟨cL2 hx, hq⟩
      · exact (disjoint_left.mp dtI hx hh).elim
    · exact Or.inl (by_contra fun hn ↦ hb ⟨subset_closure (b7M (cL2 hx)), hn⟩)
  obtain ⟨I⟩ := mKH he J K hJ hK f₀ f₁ hf₀ hf₁ bQT bK5
    b3l b7M (Q₀ ∪ H₀) (Q₁ ∪ H₁) cL5 c59 hp₀ hp₁ fq hinterior
    C D hCS hDS bqH himage hrest hO ((image_mono ksz).trans rBq.image_subset)
  obtain ⟨_, hIH₀, _, hIH₁⟩ := I.acwn hQ₀ hH₀ hQH₀ hQ₁ hH₁ hQH₁
    hp₀ hp₁ (dIo.mono_left ksz) (dtI.mono_left rBp)
  obtain ⟨c₀, c₁, τ, hc₀, hc₁, cUH, efv, cSC, cL1, acwF, acwG,
    aKi, b1p, _, bRV, bHG, _, hτ, hτe, hτR, hτO, _,
    cLF, dtH, ba4, a5v, a4U⟩ :=
    acwm I hD₀ hE₀ hD₁ hE₁
      (e1B.trans a5N.symm.subset) a8F cLX c4M
  have ft3 : Disjoint (c₀ '' source) H₀ := acwF.symm ▸ hIH₀
  have hc₁H : Disjoint (c₁ '' source) H₁ := acwG.symm ▸ hIH₁
  have dgD (p : P2) (hp : p ∈ source) : c₀ p ∈ Q₀ ↔ p.1 = 0 ∨ p.1 = 1 := by
    have hnot : c₀ p ∉ H₀ := fun hh ↦ disjoint_left.mp ft3 ⟨p, hp, rfl⟩ hh
    have hp' := hp₀ (c₀ p) (cSC hp)
    rw [cLF p hp, a4U ((p.2, -p.2), p.1)
      (brU true hp)] at hp'
    simpa only [mem_union, hnot, or_false] using hp'.symm
  have e1A (p : P2) (hp : p ∈ source) : c₁ p ∈ Q₁ ↔ p.1 = 0 ∨ p.1 = 1 := by
    have hnot : c₁ p ∉ H₁ := fun hh ↦ disjoint_left.mp hc₁H ⟨p, hp, rfl⟩ hh
    have hp' := hp₁ (c₁ p) (cL1 hp)
    rw [dtH p hp, a4U ((p.2, p.2), p.1)
      (brU false hp)] at hp'
    simpa only [mem_union, hnot, or_false] using hp'.symm
  have kex : U₀ ∩ C = {c₀ (0, 0), c₀ (1, 0)} := by
    rw [← cww, inter_assoc, inter_eq_right.mpr (inter_subset_right.trans ksz), ← aKi]
    exact gSC (by norm_num) dgD
  have hE₀' : c8 P2 E₀ ((E₀ ∩ Q₀) ∪ c₀ '' arm 0) := by
    rw [i2I, aKi]
    simpa only [union_comm] using hE₀
  have hEi₁ : E₁ ∩ D₁ = c₁ '' arm 0 := by rw [inter_comm, c4M, b1p]
  have hfi (c : P2 → P2) (h : IsEmbedding (fun p : source ↦ c p)) : InjOn c source :=
    fun x hx y hy hxy ↦ congrArg Subtype.val (h.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hτi : InjOn τ iG := fun x hx y hy hxy ↦
    congrArg Subtype.val (hτe.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  obtain ⟨k, hk, hki, hkR, hkH, hkF, aRx, cwq, cpk, dgC, W, hW, hin, hagree⟩ :=
    acwK hR he hO hOF.subset J hJ hT₀
    (aKi.symm ▸ hD₀) hE₀' (kex ▸ hU₀) cww a5N
    (cLX.trans aKi.symm) (b1p.symm ▸ hD₁) egS
    (a8F.trans (union_comm D₁ E₁).subset) hEi₁ hc₀ (hfi c₀ cUH) hc₁ (hfi c₁ efv)
    cSC cL1 dgD e1A bRV bHG (K.adC hK) hE₁.isCompact
    e1B dIn cL2 dIo ft3 dtI hf₀ hf₁ bQT bK5 b3l b7M rBq hDO₁
    hp₀ hp₁ rBo (fun x hx ht ↦ b1p.superset (cL3 x hx ht))
    hτ hτi hτR hτO a4U ba4 a5v cLF dtH pieces hclosed hdis aiE hconn
  obtain ⟨hb, hi⟩ := qUr hW hin hagree cpk fq hinterior
  exact ⟨k, hk, hki, hkR, hkH, hkF, aRx, cwq, cpk, dgC, hb, hi,
    W, hW, hin, hagree⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
local notation "Ann" => m9 8 1
theorem rxf
    {g : P2 → P2} {A : Set P2} {t : ℝ} (ht : t ∈ I)
    (hi : InjOn g Rect) (himage : g '' (I ×ˢ {t}) = A)
    {p : P2} (hp : p ∈ Rect) : g p ∈ A ↔ p.2 = t := by
  rw [← himage,hi.mem_image_iff (prod_mono Subset.rfl (singleton_subset_iff.mpr ht)) hp]
  exact and_iff_right hp.1
theorem rxg
    {g : P2 → P2} {A : Set P2} {t : ℝ} (ht : t ∈ I)
    (hi : InjOn g Rect) (himage : g '' ({t} ×ˢ I) = A)
    {p : P2} (hp : p ∈ Rect) : g p ∈ A ↔ p.1 = t := by
  rw [← himage,hi.mem_image_iff (prod_mono (singleton_subset_iff.mpr ht) Subset.rfl) hp]
  exact and_iff_left hp.2
theorem acja
    {X : Type*} [Qb X] {R Q : Set X} {center : Set P2}
    {f : P2 → X} {c g : P2 → P2} {τ : C3 → X}
    (M : dKp c f Q center)
    (j : Bool) (hτ : InjOn τ iG)
    (hpre : Ann ∩ f ⁻¹' (τ '' iG) = c '' source)
    (aer : ∀ p ∈ source, f (c p) = τ (aIu j p))
    (aBq : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hg : BijOn g Rect M.carrier)
    (o9 : g '' (I ×ˢ {(0 : ℝ)}) = M.carrier ∩ frontier br9)
    (hinner : g '' (I ×ˢ {(1 : ℝ)}) = M.carrier ∩ frontier bw7)
    (abH : g '' ({(0 : ℝ)} ×ˢ I) = c '' arm (-1))
    (mo : g '' ({(1 : ℝ)} ×ˢ I) = c '' arm 1) :
    ∀ p ∈ Rect,
      (f (g p) ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (f (g p) ∈ τ '' aht.arn 1 ↔ p.1 = 0 ∨ p.1 = 1) ∧
      (f (g p) ∈ frontier R ∩ (τ '' aht.arn 1) ↔
        (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1)) := by
  have kS := aht.krg j hτ hpre aer
    M.ejW M.contact
  have lW : frontier Ann = frontier br9 ∪ frontier bw7 := by
    ext x
    simp only [mem_union,b8g,bY9,
      bzm]
  intro p hp
  have hpM := hg.1 hp
  have h0 := rxf (by norm_num) hg.2.1 o9 hp
  have h1 := rxf (by norm_num) hg.2.1 hinner hp
  have hm := rxg (by norm_num) hg.2.1 abH hp
  have aeB := rxg (by norm_num) hg.2.1 mo hp
  have hR : f (g p) ∈ frontier R ↔ p.2 = 0 ∨ p.2 = 1 := by
    rw [aBq _ (M.ejW hpM),lW]
    simpa only [mem_union,mem_inter_iff,hpM,true_and] using or_congr h0 h1
  have hL : f (g p) ∈ τ '' aht.arn 1 ↔ p.1 = 0 ∨ p.1 = 1 := by
    rw [(kS _ hpM).2,image_union]
    exact or_congr hm aeB
  exact ⟨hR,hL,by rw [mem_inter_iff,hR,hL,and_comm]⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aBM
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
def toRectangle : V2 →ᴬ[ℝ] P2 :=
  ((1 / 2 : ℝ) • ((ContinuousLinearMap.proj (0 : Fin 2) : V2 →L[ℝ] ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ V2 (1 : ℝ))).prod
  ((1 / 2 : ℝ) • ((ContinuousLinearMap.proj (1 : Fin 2) : V2 →L[ℝ] ℝ).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ V2 (1 : ℝ)))
@[simp] theorem toRectangle_apply (z : V2) :
    toRectangle z = ((z 0 + 1) / 2,(z 1 + 1) / 2) := by
  simp [toRectangle,div_eq_mul_inv,mul_comm,mul_add]
def bBz (p : P2) : V2 := ![2*p.1-1,2*p.2-1]
@[simp] theorem krd (z : V2) :
    bBz (toRectangle z) = z := by
  funext i
  fin_cases i <;> simp [bBz] <;> ring
@[simp] theorem toRectangle_fromRectangle (p : P2) :
    toRectangle (bBz p) = p := by
  apply Prod.ext <;> simp [bBz]
def homeomorph : V2 ≃ₜ P2 where
  toFun := toRectangle
  invFun := bBz
  left_inv := krd
  right_inv := toRectangle_fromRectangle
  continuous_toFun := toRectangle.continuous
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [bBz] <;> fun_prop
theorem rw7 (z : V2) : z ∈ Disk ↔
    z 0 ∈ Icc (-1 : ℝ) 1 ∧ z 1 ∈ Icc (-1 : ℝ) 1 := by
  rw [closedBall_pi _ zero_le_one]
  simp only [mem_pi,mem_univ,forall_true_left,Pi.zero_apply,Real.closedBall_eq_Icc,
    zero_sub,zero_add]
  constructor
  · intro h; exact ⟨h 0,h 1⟩
  · rintro ⟨h0,h1⟩ i
    fin_cases i
    · exact h0
    · exact h1
theorem toRectangle_mem_iff (z : V2) : toRectangle z ∈ Rect ↔ z ∈ Disk := by
  rw [toRectangle_apply,rw7]
  simp only [mem_prod,mem_Icc]
  constructor <;> rintro ⟨⟨h0,h1⟩,⟨h2,h3⟩⟩ <;>
    constructor <;> constructor <;> linarith
theorem toRectangle_bijOn : BijOn toRectangle Disk Rect := by
  refine ⟨fun z hz => (toRectangle_mem_iff z).mpr hz,homeomorph.injective.injOn,?_⟩
  intro p hp
  refine ⟨bBz p,?_,toRectangle_fromRectangle p⟩
  exact (toRectangle_mem_iff _).mp ((toRectangle_fromRectangle p).symm ▸ hp)
theorem toRectangle_image : toRectangle '' Disk = Rect := toRectangle_bijOn.image_eq
theorem toRectangle_rim_image : toRectangle '' Rim = frontier Rect := by
  have h := homeomorph.image_frontier Disk
  change toRectangle '' frontier Disk = frontier (toRectangle '' Disk) at h
  rwa [frontier_closedBall _ one_ne_zero,toRectangle_image] at h
theorem toRectangle_rim_iff (z : V2) : toRectangle z ∈ frontier Rect ↔ z ∈ Rim := by
  rw [← toRectangle_rim_image]
  exact homeomorph.injective.mem_set_image
theorem toRectangle_finitePL : fF toRectangle Disk := by
  obtain ⟨K,hK,hKs⟩ := SimplicialComplex.eBB
    (0 : V2) zero_le_one
  exact ⟨K,hK,hKs,K.wY toRectangle⟩
theorem i1V : fF bBz Rect := by
  obtain ⟨H,hH,hvalue⟩ := toRectangle_finitePL.akI
    homeomorph.injective.injOn
  obtain ⟨p,hp,bGc⟩ := hH.symm
  have hp' : fF p Rect := toRectangle_image ▸ hp
  apply hp'.congr
  intro x hx
  let y : toRectangle '' Disk := ⟨x,toRectangle_image.symm.subset hx⟩
  have hq : toRectangle (H.symm y) = x :=
    (hvalue (H.symm y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
  have hv : (H.symm y : V2) = bBz x :=
    homeomorph.injective (hq.trans (toRectangle_fromRectangle x).symm)
  exact (bGc y).symm.trans hv
theorem rw8
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {Q : Set X} {k : P2 → X}
    (hk : e5 e k Rect)
    (hki : IsEmbedding (fun p : Rect => k p)) (hkQ : MapsTo k Rect Q)
    (kZ : ∀ p ∈ Rect, k p ∈ frontier Q ↔ p ∈ frontier Rect) :
    e5 e (k ∘ toRectangle) Disk ∧
      IsEmbedding (fun z : Disk => k (toRectangle z)) ∧
      MapsTo (k ∘ toRectangle) Disk Q ∧
      (∀ z : Disk, k (toRectangle z) ∈ frontier Q ↔ (z : V2) ∈ Rim) ∧
      (k ∘ toRectangle) '' Disk = k '' Rect ∧
      (k ∘ toRectangle) '' Rim = k '' frontier Rect ∧
      (∀ t : ℝ, (k ∘ toRectangle) ![-1,2*t-1] = k (0,t)) ∧
      (∀ t : ℝ, (k ∘ toRectangle) ![1,2*t-1] = k (1,t)) ∧
      (∀ t : ℝ, (k ∘ toRectangle) ![2*t-1,-1] = k (t,0)) ∧
      (∀ t : ℝ, (k ∘ toRectangle) ![2*t-1,1] = k (t,1)) := by
  have hq := toRectangle_finitePL
  obtain ⟨K,hK,hKs,_⟩ := hq
  have hj : e5 e (k ∘ toRectangle) Disk := by
    exact hKs ▸ hk.afH K hK (hKs.symm ▸ toRectangle_finitePL)
      (fun z hz => toRectangle_bijOn.1 (hKs.subset hz))
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨hj,?_,fun z hz => hkQ (toRectangle_bijOn.1 hz),?_,?_,?_,?_,?_,?_,?_⟩
  · apply (hj.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro x y hxy
    have h := hki.injective (a₁ := ⟨toRectangle x,toRectangle_bijOn.1 x.property⟩)
      (a₂ := ⟨toRectangle y,toRectangle_bijOn.1 y.property⟩) hxy
    exact Subtype.ext (homeomorph.injective (congrArg Subtype.val h))
  · intro z
    exact (kZ _ (toRectangle_bijOn.1 z.property)).trans (toRectangle_rim_iff z)
  · exact (image_image k toRectangle Disk).symm.trans (congrArg (fun s => k '' s) toRectangle_image)
  · exact (image_image k toRectangle Rim).symm.trans (congrArg (fun s => k '' s) toRectangle_rim_image)
  · intro t
    simp
  · intro t
    simp
  · intro t
    simp
  · intro t
    simp
end PoincareMT.aY.dO.Annuli.aBM
end
end
