/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part261
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem nax {f g : V3 → ℝ} {U : Set V3}
    (hf : k7 f U) (hg : ContinuousOn g U)
    (ao3 : ∀ x ∈ U, g x = 0 ∨ g x = f x) : k7 g U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hLK, hgL⟩ := (hfK.afb hK).nay
    (hg.mono hKU) (fun y hy => ao3 y (hKU hy))
  exact ⟨L, hL, hLK.symm ▸ hxK, hLK ▸ hKU, hgL⟩
private theorem rrZ
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    {R : Set X0} (heR : j3 e R) (q : C(X0, C0))
    {cut a b : ℝ} (ha : cut < a) (hab : a ≤ b) (hb : b < cut + p)
    (hR : R ⊆ q ⁻¹' AddCircle.nV p a b)
    (hlocal : ∀ i, let A := AddCircle.openPartialHomeomorphCoe p cut
      k7 ((A.symm ∘ q) ∘ (e i).symm)
        ((e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' A.target)))
    (w : C(X0, ℝ))
    (hw : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    (ara : ∀ x ∉ interior R, w x = 0) :
    let n := (AddCircle.openPartialHomeomorphCoe p cut).symm ∘ q
    ∃ v : C(X0, ℝ),
      (∀ i, k7 (v ∘ (e i).symm) (e i).target) ∧
      (∀ x ∉ interior R, v x = 0) ∧ (∀ x, w x = 0 → v x = 0) ∧
      (∀ x ∈ R, n x + w x ∈ Icc a b → v x = w x) ∧
      ∀ x ∈ R, ∀ t : unitInterval, q x + (((t : ℝ) * v x : ℝ) : C0) ∈
        AddCircle.nV p a b := by
  classical
  intro n
  let J := AddCircle.openPartialHomeomorphCoe p cut
  let U := q ⁻¹' J.target
  have hU : IsOpen U := J.open_target.preimage q.continuous
  have hsource (s : ℝ) (hs : s ∈ Icc a b) : s ∈ J.source :=
    ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hn (x : X0) (hx : x ∈ R) : n x ∈ Icc a b ∧ ((n x : ℝ) : C0) = q x := by
    obtain ⟨s, hs, hsq⟩ := hR hx
    have heq : n x = s := by
      change J.symm (q x) = s
      rw [← hsq]
      exact J.left_inv (hsource s hs)
    rw [heq]
    exact ⟨hs, hsq⟩
  have hRU : R ⊆ U := by
    intro x hx
    change q x ∈ J.target
    rw [← (hn x hx).2]
    exact J.map_source (hsource (n x) (hn x hx).1)
  have hnc : ContinuousOn n U := J.continuousOn_symm.comp
    q.continuous.continuousOn (fun _ hx => hx)
  let k : X0 → ℝ := fun x => max a (min b (n x + w x)) - n x
  have hkR : ContinuousOn k R :=
    (continuousOn_const.sup (continuousOn_const.inf
      ((hnc.mono hRU).add w.continuous.continuousOn))).sub (hnc.mono hRU)
  have bIa (x : X0) (hx : x ∈ R) (hwx : w x = 0) : k x = 0 := by
    dsimp only [k]
    rw [hwx]
    simp only [add_zero, min_eq_right (hn x hx).1.2, max_eq_right (hn x hx).1.1, sub_self]
  have bbt (x : X0) (hx : x ∈ frontier R) : k x = 0 :=
    bIa x (heR.closed.frontier_subset hx) (ara x hx.2)
  let v : C(X0, ℝ) := ⟨R.piecewise k (fun _ => 0), continuous_piecewise bbt
    (by simpa only [heR.closed.closure_eq] using hkR) continuousOn_const⟩
  have hvR (x : X0) (hx : x ∈ R) : v x = k x := piecewise_eq_of_mem R k (fun _ => 0) hx
  have ejP (x : X0) (hx : x ∉ R) : v x = 0 := piecewise_eq_of_notMem R k (fun _ => 0) hx
  have aom (x : X0) (hx : w x = 0) : v x = 0 := by
    by_cases hxR : x ∈ R
    · rw [hvR x hxR, bIa x hxR hx]
    · exact ejP x hxR
  have naz (x : X0) : v x = 0 ∨ v x = k x := by
    by_cases hx : x ∈ R
    · exact Or.inr (hvR x hx)
    · exact Or.inl (ejP x hx)
  refine ⟨v, ?_, fun x hx => aom x (ara x hx), aom, ?_, ?_⟩
  · intro i
    let B := (e i).target ∩ (e i).symm ⁻¹' U
    have hB : IsOpen B := (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    have i0O : k7 (n ∘ (e i).symm) B := hlocal i
    have bhZ : k7 (k ∘ (e i).symm) B := by
      have a3w := adV (ContinuousAffineMap.const ℝ V3 a) hB
      have coX := adV (ContinuousAffineMap.const ℝ V3 b) hB
      exact ((a3w.max (coX.min (i0O.add ((hw i).mono hB inter_subset_left)))).add
        i0O.neg).congr (fun _ _ => by dsimp [k]; ring)
    have hvB := nax bhZ
      ((v.continuous.comp_continuousOn (e i).continuousOn_symm).mono inter_subset_left)
      (fun z _ => naz ((e i).symm z))
    apply k7.locality
    intro z hz
    by_cases hxR : (e i).symm z ∈ R
    · exact ⟨B, ⟨hz, hRU hxR⟩, hvB.mono ((e i).open_target.inter hB) inter_subset_right⟩
    · let O := (e i).target ∩ (e i).symm ⁻¹' Rᶜ
      have hO : IsOpen O := (e i).symm.continuousOn.isOpen_inter_preimage
        (e i).open_target heR.closed.isOpen_compl
      have gdt : k7 (v ∘ (e i).symm) O :=
        (adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ)) hO).congr
          (fun y hy => (ejP _ hy.2).symm)
      exact ⟨O, ⟨hz, hxR⟩, gdt.mono ((e i).open_target.inter hO) inter_subset_right⟩
  · intro x hx hbound
    rw [hvR x hx]
    dsimp only [k]
    rw [min_eq_right hbound.2, max_eq_right hbound.1]
    ring
  · intro x hx t
    rw [← (hn x hx).2, ← AddCircle.coe_add]
    refine ⟨n x + (t : ℝ) * v x, ?_, rfl⟩
    rw [hvR x hx]
    have hc : max a (min b (n x + w x)) ∈ Icc a b :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hh := (convex_Icc a b) (hn x hx).1 hc
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
    convert hh using 1
    dsimp only [k]
    ring
theorem ab4Z
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (heR : j3 e R) {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha ≤ beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a ≤ b) (hb : b < aZj + p)
    (fO : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (kJ : R ⊆ wM phi ⁻¹' AddCircle.nV p a b)
    (W : C(X0, V3))
    (cU5 : ∀ i, k7 (W ∘ (e i).symm) (e i).target)
    (hW0 : ∀ x, W x 0 = 0) (aRb : ∀ x ∉ interior R, W x = 0) :
    let n := (AddCircle.openPartialHomeomorphCoe p cut).symm ∘ rG phi
    let m := (AddCircle.openPartialHomeomorphCoe p aZj).symm ∘ wM phi
    ∃ V : C(X0, V3),
      (∀ i, k7 (V ∘ (e i).symm) (e i).target) ∧
      (∀ x, V x 0 = 0) ∧ (∀ x ∉ interior R, V x = 0) ∧
      (∀ x, W x = 0 → V x = 0) ∧
      (∀ x ∈ R, n x + W x 2 ∈ Icc alpha beta → m x + W x 1 ∈ Icc a b → V x = W x) ∧
      ∀ x ∈ R, ∀ t : unitInterval,
        (Q0 (aOP
          ((t : ℝ) • V x, q5 phi x))).2 ∈
            AddCircle.nV p alpha beta ∧
        (Q0 (aOP
          ((t : ℝ) • V x, q5 phi x))).1.2 ∈
            AddCircle.nV p a b := by
  intro n m
  let coord (k : Fin 3) : C(X0, ℝ) := ⟨fun x => W x k, (continuous_apply k).comp W.continuous⟩
  have jU (k : Fin 3) (i : ι) :
      k7 ((coord k) ∘ (e i).symm) (e i).target := by
    have h := (adV
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).toContinuousAffineMap
      isOpen_univ).comp (cU5 i)
    rw [preimage_univ, inter_univ] at h
    exact h.congr (fun _ _ => rfl)
  obtain ⟨v, hv, aom, ab45, ab46, ab47⟩ := rrZ
    e heR (rG phi) aal hab aam fO
    (fun i => jw.i0N hd cut i)
    (coord 2) (jU 2) (fun x hx => congrFun (aRb x hx) 2)
  obtain ⟨w, hw, ara, ab48, ab49, ab5a⟩ := rrZ
    e heR (wM phi) ha horder hb kJ
    (fun i => kp7 e d hd phi jw aZj i)
    (coord 1) (jU 1) (fun x hx => congrFun (aRb x hx) 1)
  let V : C(X0, V3) := ⟨fun x => ![0, w x, v x], by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const
    · exact w.continuous
    · exact v.continuous⟩
  refine ⟨V, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    apply k7.pi (e i).open_target
    intro k
    fin_cases k
    · exact adV (ContinuousAffineMap.const ℝ V3 (0 : ℝ)) (e i).open_target
    · exact hw i
    · exact hv i
  · intro x hx
    change ![0, w x, v x] = 0
    rw [ara x hx, aom x hx]
    ext k
    fin_cases k <;> rfl
  · intro x hx
    change ![0, w x, v x] = 0
    rw [ab48 x (congrFun hx 1), ab45 x (congrFun hx 2)]
    ext k
    fin_cases k <;> rfl
  · intro x hx kYj kYm
    change ![0, w x, v x] = W x
    rw [ab49 x hx kYm, ab46 x hx kYj]
    ext k
    fin_cases k
    · exact (hW0 x).symm
    · rfl
    · rfl
  · intro x hx t
    rw [c5Y]
    exact ⟨ab47 x hx t, ab5a x hx t⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
theorem abXp
    {V α β : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {e : α → OpenPartialHomeomorph X V3} {d : β → OpenPartialHomeomorph X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (cW : frontier (wQ phi a b) =
      (wQ phi a b ∩ frontier R) ∪
        (v7 phi (a : C) ∪ v7 phi (b : C)))
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (q : V → frontier (wQ phi a b))
    (akv : e5 e (fun z => (q z : X)) K.space) :
    ∃ J : SimplicialComplex ℝ V, J.faces.Finite ∧ J.space = K.space ∧
      ∀ s ∈ J.faces,
        MapsTo (fun z => (q z : X)) (convexHull ℝ (s : Set V)) (frontier R) ∨
        MapsTo (fun z => (q z : X)) (convexHull ℝ (s : Set V)) (v7 phi (a : C)) ∨
        MapsTo (fun z => (q z : X)) (convexHull ℝ (s : Set V)) (v7 phi (b : C)) := by
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  have hNc := bRh phi a b
  have hqN (y : V) : (q y : X) ∈ wQ phi a b :=
    hNc.isClosed.frontier_subset (q y).property
  let qR : V → R := fun y => ⟨q y, a7n phi a b (hqN y)⟩
  have hqR : ContinuousOn qR K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr akv.continuousOn
  let phase : C(R, C) := (aZi phi).comp
    ⟨aoO (Fin 1) (Fin 2) L,
      (aoO (Fin 1) (Fin 2) L).continuous⟩
  let A := AddCircle.openPartialHomeomorphCoe p c
  let t := fun y => A.symm (phase (qR y))
  have ht (y : V) : t y ∈ Icc a b ∧ ((t y : ℝ) : C) = phase (qR y) := by
    obtain ⟨u, hu, huq⟩ := (bw1 phi a b (qR y)).mp (hqN y)
    have huA : u ∈ A.source := ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
    have htu : t y = u := by
      change (u : C) = phase (qR y) at huq
      change A.symm (phase (qR y)) = u
      rw [← huq]
      exact A.left_inv huA
    rw [htu]
    exact ⟨hu, huq⟩
  have htI (y : V) : t y ∈ Ico c (c + p) :=
    ⟨ha.le.trans (ht y).1.1, (ht y).1.2.trans_lt hb⟩
  have haI : a ∈ Ico c (c + p) := ⟨ha.le, hab.trans hb⟩
  have hbI : b ∈ Ico c (c + p) := ⟨(ha.trans hab).le, hb⟩
  have ef9 : fF t K.space :=
    ko1 hd phi jw K hK qR hqR akv c
      (by
        intro y _ hy
        have hcI : c ∈ Ico c (c + p) := ⟨le_rfl, by norm_num⟩
        have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (htI y) hcI).mp
          ((ht y).2.trans hy)
        linarith [(ht y).1.1])
  obtain ⟨J, hJ, hJK, htJ⟩ := ef9
  refine ⟨J, hJ, hJK, ?_⟩
  intro s hs
  obtain ⟨l, hl⟩ := htJ s hs
  have hsub : convexHull ℝ (s : Set V) ⊆ K.space :=
    (J.convexHull_subset_space hs).trans hJK.subset
  have aAb (y : V) (hy : y ∈ convexHull ℝ (s : Set V))
      (hly : l y ∈ Ioo a b) : (q y : X) ∈ frontier R := by
    rcases cW.subset (q y).property with hqy | hqa | hqb
    · exact hqy.2
    · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (htI y) haI).mp
        ((ht y).2.trans ((beJ phi (a : C) (qR y)).mp hqa))
      exact False.elim (by rw [← hl hy, heq] at hly; exact lt_irrefl _ hly.1)
    · have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico (htI y) hbI).mp
        ((ht y).2.trans ((beJ phi (b : C) (qR y)).mp hqb))
      exact False.elim (by rw [← hl hy, heq] at hly; exact lt_irrefl _ hly.2)
  have hcases := rnE
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed (convex_convexHull ℝ _)
    (akv.continuousOn.mono hsub) isClosed_frontier l hab
    (fun y hy => (hl hy) ▸ (ht y).1) aAb
  rcases hcases with hold | hleft | hright
  · exact Or.inl hold
  · refine Or.inr (Or.inl ?_)
    intro y hy
    apply (beJ phi (a : C) (qR y)).mpr
    exact (ht y).2.symm.trans
      (congrArg (fun r : ℝ => (r : C)) ((hl hy).trans (hleft y hy)))
  · refine Or.inr (Or.inr ?_)
    intro y hy
    apply (beJ phi (b : C) (qR y)).mpr
    exact (ht y).2.symm.trans
      (congrArg (fun r : ℝ => (r : C)) ((hl hy).trans (hright y hy)))
end PoincareMT.aY.acr
end
