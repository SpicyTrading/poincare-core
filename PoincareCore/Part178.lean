/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part173
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
private theorem zSy
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) (hcover : U ∪ V = univ) :
    IsClopen U ∧ IsClopen V ∧
      (∀ x, Xor (connectedComponent x ⊆ U) (connectedComponent x ⊆ V)) ∧
      ∃ E : ConnectedComponents X ≃ ConnectedComponents U ⊕ ConnectedComponents V,
        (∀ x : U, E (ConnectedComponents.mk x.val) =
          Sum.inl (ConnectedComponents.mk x)) ∧
        ∀ x : V, E (ConnectedComponents.mk x.val) =
          Sum.inr (ConnectedComponents.mk x) := by
  have hcompl : Uᶜ = V := by
    ext x
    constructor
    · intro hx
      rcases hcover.symm ▸ mem_univ x with hu | hv
      · exact (hx hu).elim
      · exact hv
    · intro hx hu
      exact disjoint_left.mp hUV hu hx
  have hUc : IsClopen U := ⟨by rwa [← isOpen_compl_iff, hcompl], hU⟩
  have hVc : IsClopen V := ⟨by rw [← hcompl]; exact hU.isClosed_compl, hV⟩
  let W : Bool → Set X
    | false => U
    | true => V
  have dfo (i : Bool) : IsClopen (W i) := by cases i <;> assumption
  have dsv : Pairwise (Disjoint on W) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hUV
    · exact hUV.symm
    · exact (hij rfl).elim
  have b2P : ⋃ i, W i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    rcases hcover.symm ▸ mem_univ x with hu | hv
    · exact ⟨false, hu⟩
    · exact ⟨true, hv⟩
  let Q : (Σ i, ConnectedComponents (W i)) ≃
      ConnectedComponents U ⊕ ConnectedComponents V := {
    toFun := fun z => match z with
      | ⟨false, y⟩ => Sum.inl y
      | ⟨true, y⟩ => Sum.inr y
    invFun := fun z => match z with
      | Sum.inl y => ⟨false, y⟩
      | Sum.inr y => ⟨true, y⟩
    left_inv := by rintro ⟨(_ | _), y⟩ <;> rfl
    right_inv := by rintro (y | y) <;> rfl }
  let E := (ConnectedComponents.equivOfIsClopen dfo dsv b2P).trans Q
  refine ⟨hUc, hVc, ?_, E, ?_, ?_⟩
  · intro x
    have hnot (hu : connectedComponent x ⊆ U) (hv : connectedComponent x ⊆ V) : False :=
      disjoint_left.mp hUV (hu mem_connectedComponent) (hv mem_connectedComponent)
    rcases hcover.symm ▸ mem_univ x with hu | hv
    · exact Or.inl ⟨hUc.connectedComponent_subset hu,
        fun hv => hnot (hUc.connectedComponent_subset hu) hv⟩
    · exact Or.inr ⟨hVc.connectedComponent_subset hv,
        fun hu => hnot hu (hVc.connectedComponent_subset hv)⟩
  · intro x
    change Q (ConnectedComponents.equivOfIsClopen dfo dsv b2P
      (ConnectedComponents.mk x.val)) = _
    rw [ConnectedComponents.equivOfIsClopen_mk (i := false) dfo dsv b2P x.val
      (show x.val ∈ W false from x.property)]
    rfl
  · intro x
    change Q (ConnectedComponents.equivOfIsClopen dfo dsv b2P
      (ConnectedComponents.mk x.val)) = _
    rw [ConnectedComponents.equivOfIsClopen_mk (i := true) dfo dsv b2P x.val
      (show x.val ∈ W true from x.property)]
    rfl
theorem zSz
    {h : S2 → Real} {c ε a k : Real} (haε : a < ε) (hk : a < |k - c|)
    (T : OpenPartialHomeomorph (S1 × Real) S2)
    (ju : ∀ q t, t ∈ Ioo (-ε) ε → h (T (q, t)) = c + t)
    (ap9 apw : OpenPartialHomeomorph E2 S2)
    (dWr : closedBall 0 1 ⊆ ap9.source) (dsj : closedBall 0 1 ⊆ apw.source)
    (hdisjoint : Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1))
    (abC : T '' (univ ×ˢ Icc (-a) a) =
      (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ) :
    let L := h ⁻¹' {k}
    let bge : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
    let bBf : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
    L = (L ∩ ap9 '' ball 0 1) ∪ (L ∩ apw '' ball 0 1) ∧
      IsClopen bge ∧ IsClopen bBf ∧
      (∀ x : L, Xor (connectedComponent x ⊆ bge) (connectedComponent x ⊆ bBf)) ∧
      ∃ E : ConnectedComponents L ≃ ConnectedComponents bge ⊕ ConnectedComponents bBf,
        (∀ x : bge, E (ConnectedComponents.mk x.val) =
          Sum.inl (ConnectedComponents.mk x)) ∧
        ∀ x : bBf, E (ConnectedComponents.mk x.val) =
          Sum.inr (ConnectedComponents.mk x) := by
  let L := h ⁻¹' {k}
  let U : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
  let V : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
  have kO (x : L) : x.val ∉ T '' (univ ×ˢ Icc (-a) a) := by
    rintro ⟨⟨q, t⟩, ht, hTx⟩
    have htε : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    have heq := ju q t htε
    rw [hTx] at heq
    have bEx : h x.val = k := x.property
    have htc : k - c = t := by linarith
    exact (not_le_of_gt hk) (htc ▸ abs_le.mpr ht.2)
  have hU : IsOpen U :=
    (ap9.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans dWr)).preimage
      continuous_subtype_val
  have hV : IsOpen V :=
    (apw.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans dsj)).preimage
      continuous_subtype_val
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp hdisjoint
      (image_mono ball_subset_closedBall hx) (image_mono ball_subset_closedBall hy)
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    have hx := kO x
    rw [abC] at hx
    exact not_not.mp hx
  refine ⟨?_, zSy hU hV hUV hcover⟩
  ext x
  constructor
  · intro hx
    have hmem : (⟨x, hx⟩ : L) ∈ U ∪ V := hcover.symm ▸ mem_univ _
    rcases hmem with hu | hv
    · exact Or.inl ⟨hx, hu⟩
    · exact Or.inr ⟨hx, hv⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
theorem zSA
    {h : S2 → Real} {c ε a k : Real} (haε : a < ε) (hk : a < |k - c|)
    (T : OpenPartialHomeomorph (S1 × Real) S2)
    (ju : ∀ q t, t ∈ Ioo (-ε) ε → h (T (q, t)) = c + t)
    (ap9 apw : OpenPartialHomeomorph E2 S2)
    (dWr : closedBall 0 1 ⊆ ap9.source) (dsj : closedBall 0 1 ⊆ apw.source)
    (hdisjoint : Disjoint (ap9 '' closedBall 0 1) (apw '' closedBall 0 1))
    (abC : T '' (univ ×ˢ Icc (-a) a) =
      (ap9 '' ball 0 1 ∪ apw '' ball 0 1)ᶜ)
    [Finite (ConnectedComponents (h ⁻¹' {k}))] :
    let L := h ⁻¹' {k}
    let bge : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
    let bBf : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
    Finite (ConnectedComponents bge) ∧ Finite (ConnectedComponents bBf) ∧
      Nat.card (ConnectedComponents bge) + Nat.card (ConnectedComponents bBf) =
        Nat.card (ConnectedComponents L) := by
  let L := h ⁻¹' {k}
  let U : Set L := Subtype.val ⁻¹' (ap9 '' ball 0 1)
  let V : Set L := Subtype.val ⁻¹' (apw '' ball 0 1)
  obtain ⟨_, _, _, _, E, _⟩ := zSz haε hk T ju
    ap9 apw dWr dsj hdisjoint abC
  let : Finite (ConnectedComponents U ⊕ ConnectedComponents V) :=
    Finite.of_equiv (ConnectedComponents L) E
  let : Finite (ConnectedComponents U) := Finite.of_injective
    (Sum.inl : ConnectedComponents U → ConnectedComponents U ⊕ ConnectedComponents V)
    Sum.inl_injective
  let : Finite (ConnectedComponents V) := Finite.of_injective
    (Sum.inr : ConnectedComponents V → ConnectedComponents U ⊕ ConnectedComponents V)
    Sum.inr_injective
  refine ⟨inferInstance, inferInstance, ?_⟩
  simpa only [Nat.card_sum] using (Nat.card_congr E).symm
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : EuclideanSpace Real (Fin 3)) 1
theorem zDq
    {h : S2 → Real} (hh : Continuous h) {b : Real}
    {C : S1 → S2} (hC : ContMDiff (𝓡 1) (𝓡 2) ∞ C)
    (hCi : Injective C) (hCd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q))
    (oW : {q | h q = b} = range C)
    (hbelow : ∃ q, h q < b) {p : S2} (hp : b < h p) :
    ∃ m : OpenPartialHomeomorph E2 S2,
      closedBall 0 1 ⊆ m.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ m m.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ m.symm m.target ∧
      m '' closedBall 0 1 = {q | b ≤ h q} ∧
      m '' ball 0 1 = {q | b < h q} ∧
      m '' sphere (0 : E2) 1 = range C ∧
      m '' closedBall 0 1 = closure (connectedComponentIn (h ⁻¹' Ioi b) p) := by
  have hclosed : IsClosed {q : S2 | b ≤ h q} := isClosed_le continuous_const hh
  have kZ : {q : S2 | b ≤ h q} ≠ univ := by
    intro heq
    obtain ⟨q, hq⟩ := hbelow
    exact hq.not_ge (heq.symm.subset (mem_univ q))
  have cW : frontier {q : S2 | b ≤ h q} ⊆ range C := by
    intro q hq
    have hf := hh.frontier_preimage_subset (Ici b) hq
    apply oW.subset
    simpa only [frontier_Ici, mem_preimage, mem_singleton_iff, mem_ofPred_eq] using hf
  have hopen : IsOpen {q : S2 | b < h q} := isOpen_lt continuous_const hh
  have lU : {q : S2 | b < h q} ⊆ interior {q | b ≤ h q} :=
    hopen.subset_interior_iff.mpr (fun q hq => (show b < h q from hq).le)
  have hne : (interior {q : S2 | b ≤ h q} \ range C).Nonempty := by
    refine ⟨p, lU hp, ?_⟩
    intro hpc
    have heq : h p = b := oW.symm.subset hpc
    exact hp.ne' heq
  obtain ⟨m, hs, hm, hmi, hc, hb⟩ :=
    iHI hC hCi hCd
      hclosed kZ cW hne
  have hball : m '' ball (0 : E2) 1 = {q | b < h q} := by
    apply Subset.antisymm
    · rintro q ⟨x, hx, rfl⟩
      have hle : b ≤ h (m x) := hc.subset (mem_image_of_mem m (ball_subset_closedBall hx))
      apply lt_of_le_of_ne hle
      intro heq
      have hmc : m x ∈ range C := oW ▸ heq.symm
      obtain ⟨y, hy, hyx⟩ := hb.symm ▸ hmc
      have hxy := m.injOn (hs (sphere_subset_closedBall hy))
        (hs (ball_subset_closedBall hx)) hyx
      rw [hxy, mem_sphere_zero_iff_norm] at hy
      have hlt := mem_ball_zero_iff.mp hx
      linarith
    · rw [m.cbD hs hc]
      exact lU
  have hconn : IsPreconnected (h ⁻¹' Ioi b) := by
    rw [show h ⁻¹' Ioi b = m '' ball (0 : E2) 1 from hball.symm]
    exact isPreconnected_ball.image m
      (m.continuousOn.mono (ball_subset_closedBall.trans hs))
  have hcomp : connectedComponentIn (h ⁻¹' Ioi b) p = h ⁻¹' Ioi b :=
    (connectedComponentIn_subset _ _).antisymm
      (hconn.subset_connectedComponentIn hp Subset.rfl)
  refine ⟨m, hs, hm, hmi, hc, hball, hb, ?_⟩
  rw [hcomp]
  change m '' closedBall 0 1 = closure {q | b < h q}
  rw [← hball]
  exact (bBe.cnm zero_lt_one m hs).symm
theorem zCo
    {h : S2 → Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h) {b : Real}
    (l7 : ∀ q, h q = b → mfderiv (𝓡 2) 𝓘(Real, Real) h q ≠ 0)
    {C : S1 → S2} (hC : ContMDiff (𝓡 1) (𝓡 2) ∞ C)
    (hCi : Injective C) (hCd : ∀ q, Injective (mfderiv (𝓡 1) (𝓡 2) C q))
    (oW : {q | h q = b} = range C) :
    ∃ p : S2, b < h p ∧ ∃ m : OpenPartialHomeomorph E2 S2,
      closedBall 0 1 ⊆ m.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ m m.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ m.symm m.target ∧
      m '' closedBall 0 1 = {q | b ≤ h q} ∧
      m '' ball 0 1 = {q | b < h q} ∧
      m '' sphere (0 : E2) 1 = range C ∧
      m '' closedBall 0 1 = closure (connectedComponentIn (h ⁻¹' Ioi b) p) := by
  let q : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hq : h (C q) = b := oW.symm.subset (mem_range_self q)
  obtain ⟨⟨x, _, hx⟩, ⟨p, _, hp⟩⟩ := mrx
    hh (l7 (C q) hq) hq isOpen_univ (mem_univ _)
  exact ⟨p, hp, zDq hh.continuous
    hC hCi hCd oW ⟨x, hx⟩ hp⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
