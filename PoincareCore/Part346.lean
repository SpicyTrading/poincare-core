/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part339
import PoincareCore.Part338
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp Plane.deX.deY
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private def mrm (c : Real) : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun y := y - c • (EuclideanSpace.single 2 1 : E3)
  invFun y := y + c • (EuclideanSpace.single 2 1 : E3)
  left_inv y := by simp
  right_inv y := by simp
  contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : OpenPartialHomeomorph E2 S2}
private theorem zDn
    (d : alJ M P p e)
    (oq : d.model = Saddle.Nested.shear (3 / 10))
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ ε : Real, 0 < ε ∧ ∀ t ∈ Ioc (0 : Real) ε,
      ∃ C : Fin 2 → S1 → E2,
        (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
        Disjoint (range (C 0)) (range (C 1)) ∧
        (⋃ i, range (C i)) = d.B (inner Real (M.v : E3) (g p) - t) ∧
        aOI (C 1) (C 0) := by
  let c := inner Real (M.v : E3) (g p)
  let S := mrm c
  let T := (d.transport.trans d.flatten).trans S
  have hc := eeP d zF
  rw [oq] at hc
  have cvP (y : E3) : T y 2 =
      d.scale * (y 2 - Saddle.Nested.height (d.ap8 0)) := by
    change (d.frame (d.D (d.transport y)) - c • (EuclideanSpace.single 2 1 : E3)) 2 = _
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
      mul_one]
    rw [d.bjF, d.brz, d.bUz, oq]
    change c + d.scale * (y 2 - Saddle.Nested.height (d.ap8 0)) - c = _
    ring
  obtain ⟨ε, hε, a8Y⟩ := Saddle.Nested.qpC
    T (Diffeomorph.refl (𝓡 3) E3 (n := ∞)) (fun _ => rfl) hc
    (f3b d oq zF) d.iO cvP
  refine ⟨ε, hε, ?_⟩
  intro t ht
  obtain ⟨C, hC, _, hdis, hcover, A, B, hA, hB, hBA⟩ :=
    a8Y (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hS (x : E2) : S (Saddle.toE3 x (c - t)) = Saddle.toE3 x (-t) := by
    change Saddle.toE3 x (c - t) - c • EuclideanSpace.single 2 1 = Saddle.toE3 x (-t)
    ext i
    fin_cases i <;> simp [Saddle.toE3]
  refine ⟨C, hC, hdis, hcover.trans ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      refine ⟨d.transport (d.model y), ⟨y, hy, rfl⟩, ?_⟩
      apply S.injective
      change S (d.flatten (d.transport (d.model y))) = S (Saddle.toE3 x (c - t))
      rw [hS, oq]
      exact heq
    · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
      change d.flatten (d.transport (d.model y)) = Saddle.toE3 x (c - t) at heq
      refine ⟨y, hy, ?_⟩
      change S (d.flatten (d.transport (Saddle.Nested.shear (3 / 10) y))) = _
      rw [← oq, heq, hS]
  · exact (iHx (C 1) (C 0) B A hB hA).mpr hBA
private theorem zDo
    (C D : Fin 2 → S1 → E2) (hC : ∀ i, Continuous (C i)) (hD : ∀ i, Continuous (D i))
    (bgc : Disjoint (range (C 0)) (range (C 1)))
    (bbj : Disjoint (range (D 0)) (range (D 1)))
    (hunion : (⋃ i, range (C i)) = ⋃ i, range (D i))
    (ake : aOI (D 1) (D 0)) :
    aOI (C 0) (C 1) ∨ aOI (C 1) (C 0) := by
  obtain ⟨E, hE⟩ := zAk C D hC hD bgc bbj hunion
  have hn : aOI (C (E.symm 1)) (C (E.symm 0)) := by
    rcases ake with ⟨A, hA, hin⟩
    refine ⟨A, ?_, ?_⟩
    · simpa only [hE, E.apply_symm_apply] using hA
    · simpa only [hE, E.apply_symm_apply] using hin
  have hne : E.symm 1 ≠ E.symm 0 := E.symm.injective.ne (by decide)
  generalize h1 : E.symm 1 = i at hn hne
  generalize h0 : E.symm 0 = j at hn hne
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · exact Or.inl hn
  · exact Or.inr hn
  · exact (hne rfl).elim
theorem zzV
    (d : alJ M P p e)
    (oq : d.model = Saddle.Nested.shear (3 / 10))
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ r δ : Real, 0 < r ∧ agC r ⊆ e.source ∧
      0 < δ ∧ δ < d.eta ∧ δ < r ^ 2 ∧
      ∀ t ∈ Ioc (0 : Real) δ,
        ∃ C : Fin 2 → S1 → E2,
          (∀ i, _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (C i)) ∧
          Injective (fun x : Fin 2 × S1 => C x.1 x.2) ∧
          (⋃ i, range (C i)) = d.B (inner Real (M.v : E3) (g p) - t) ∧
          (∀ i s, s ∈ Icc (-aFW r t) (aFW r t) →
            Saddle.toE2 (d.flatten (g (e (aUW t i s)))) ∈ range (C i)) ∧
          (aOI (C 0) (C 1) ∨ aOI (C 1) (C 0)) := by
  obtain ⟨r, δ, hr, hrs, hδ, hδη, hδr, hmarked⟩ :=
    mqI d zF
  obtain ⟨ε, hε, aF5⟩ := zDn d oq zF
  refine ⟨r, min δ ε, hr, hrs, lt_min hδ hε,
    (min_le_left _ _).trans_lt hδη, (min_le_left _ _).trans_lt hδr, ?_⟩
  intro t ht
  obtain ⟨C, hC, hi, hcover, ajQ⟩ :=
    hmarked t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  obtain ⟨D, hD, bbj, cft, ake⟩ :=
    aF5 t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have bgc : Disjoint (range (C 0)) (range (C 1)) := by
    apply disjoint_left.mpr
    rintro x ⟨q, hq⟩ ⟨u, hu⟩
    have heq := congrArg Prod.fst (hi (a₁ := (0, q)) (a₂ := (1, u)) (hq.trans hu.symm))
    exact (by decide : (0 : Fin 2) ≠ 1) heq
  exact ⟨C, hC, hi, hcover, ajQ,
    zDo C D (fun i => (hC i).contMDiff.continuous)
      (fun i => (hD i).contMDiff.continuous) bgc bbj (hcover.trans cft.symm) ake⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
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
theorem ab5g
    {ι : Type*} (e : ι → OpenPartialHomeomorph X0 V3) (phi : C(H0, H0))
    {R : Set X0} (hI : alo e R)
    {u v a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    {theta theta' : C0}
    (hpair : (theta = (a : C0) ∧ theta' = (b : C0)) ∨
      (theta = (b : C0) ∧ theta' = (a : C0)))
    (heN : j3 e (R ∩ aau phi ⁻¹'
      AddCircle.nV p u v))
    (cW : frontier (R ∩ aau phi ⁻¹'
      AddCircle.nV p u v) =
      ((R ∩ aau phi ⁻¹' AddCircle.nV p u v) ∩
        frontier R) ∪
      ((R ∩ aau phi ⁻¹' {theta}) ∪
        (R ∩ aau phi ⁻¹' {theta'})))
    {S U : Set X0} (hSne : S.Nonempty)
    (hS : S ⊆ R ∩ aau phi ⁻¹' {theta})
    (xO : ∀ x ∈ S,
      connectedComponentIn (R ∩ aau phi ⁻¹' {theta}) x = S)
    (lW : Disjoint S (frontier R)) (sph : oG e S)
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ D D' S' : Set X0, Nonempty (adW e D S) ∧
      Nonempty (adW e D' S') ∧ IsCompact D ∧ IsCompact D' ∧
      D' ⊆ interior R ∧ D ⊆ interior D' ∧ S ⊆ interior D' ∧ D' ⊆ D ∪ U ∧ S' ⊆ U ∧
      ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧ upper < p ∧
        a ∉ Icc lower upper ∧ b ∉ Icc lower upper ∧
        aau phi '' S' = AddCircle.nV p lower upper := by
  classical
  let : TopologicalSpace.MetrizableSpace X0 := (Q0).isEmbedding.metrizableSpace
  let : MetricSpace X0 := TopologicalSpace.metrizableSpaceMetric X0
  let q := aau phi
  let N := R ∩ q ⁻¹' AddCircle.nV p u v
  let F := R ∩ q ⁻¹' {theta}
  let F' := R ∩ q ⁻¹' {theta'}
  have hR : IsCompact R :=
    a09.of_isClosed_subset hI.1.closed (subset_univ _)
  have hN : IsCompact N := hR.inter_right
    ((AddCircle.br5 p u v).isClosed.preimage q.continuous)
  have bnf : (a : C0) ≠ (b : C0) := by
    intro h
    exact hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      (show a ∈ Ico 0 (0 + p) by constructor <;> linarith)
      (show b ∈ Ico 0 (0 + p) by constructor <;> linarith)).mp h)
  have hne : theta ≠ theta' := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact bnf
    · exact bnf.symm
  have aVG : S ⊆ interior R := by
    intro x hx
    by_contra hn
    apply disjoint_left.mp lW hx
    rw [hI.1.closed.frontier_eq]
    exact ⟨(hS hx).1, hn⟩
  obtain ⟨D, bhY, blO, ⟨ball⟩⟩ :=
    hI.kpq aVG ⟨sph⟩
  have hSF : S ⊆ frontier N := fun x hx =>
    cW.symm.subset (Or.inr (Or.inl (hS hx)))
  have bg0 : N.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    exact ⟨x, heN.closed.frontier_subset (hSF hx)⟩
  obtain ⟨s, f, m0H, i0U, aHC, g, naF, _, _, _, _, ik7, _⟩ :=
    heN.eiY hN bg0
  let : LocallyPathConnectedSpace i0U.space :=
    i0U.locallyPathConnectedSpace_of_finite ik7
  let : LocallyPathConnectedSpace (frontier N) :=
    naF.isQuotientMap.locallyPathConnectedSpace
  have hF : IsClosed F := hI.1.closed.inter (isClosed_singleton.preimage q.continuous)
  have hF' : IsClosed F' := hI.1.closed.inter (isClosed_singleton.preimage q.continuous)
  let G := (N ∩ frontier R) ∪ F'
  have hG : IsClosed G := (heN.closed.inter isClosed_frontier).union hF'
  have hsplit : frontier N = F ∪ G := by
    rw [show frontier N = (N ∩ frontier R) ∪ (F ∪ F') from cW]
    ext x
    simp only [G, mem_union]
    tauto
  have hdis : Disjoint S G := by
    apply disjoint_left.mpr
    intro x hx hxG
    rcases hxG with ajL | bcD
    · exact disjoint_left.mp lW hx ajL.2
    · exact hne ((hS hx).2.symm.trans bcD.2)
  have oL := naG hF hG hsplit hS xO hdis
  obtain ⟨x0, hx0⟩ := hSne
  have hSo : IsOpen ((Subtype.val : frontier N → X0) ⁻¹' S) := by
    rw [← oL x0 hx0, connectedComponentIn_eq_image (hSF hx0),
      preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  obtain ⟨V, hV, hVS⟩ := isOpen_induced_iff.mp hSo
  have d4H (x : X0) (hx : x ∈ frontier N) : x ∈ V ↔ x ∈ S :=
    Iff.of_eq (congrArg
      (fun A : Set (frontier N) => (⟨x, hx⟩ : frontier N) ∈ A) hVS)
  let chart := AddCircle.openPartialHomeomorphCoe p (0 : ℝ)
  let W : Set X0 := V ∩ (U ∩ (interior R ∩ q ⁻¹' chart.target))
  have hW : IsOpen W := hV.inter (hU.inter
    (isOpen_interior.inter (chart.open_target.preimage q.continuous)))
  have haT : (a : C0) ∈ chart.target := chart.map_source (by
    change 0 < a ∧ a < 0 + p
    exact ⟨ha, by linarith⟩)
  have hbT : (b : C0) ∈ chart.target := chart.map_source (by
    change 0 < b ∧ b < 0 + p
    exact ⟨ha.trans hab, by linarith⟩)
  have ct4 : theta ∈ chart.target := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact haT
    · exact hbT
  have hSW : S ⊆ W := by
    intro x hx
    refine ⟨(d4H x (hSF hx)).mpr hx, hSU hx, aVG hx, ?_⟩
    change q x ∈ chart.target
    rw [show q x = theta from (hS hx).2]
    exact ct4
  have j8 (x : X0) (hx : x ∈ W) : x ∈ frontier N ↔ x ∈ S :=
    ⟨fun hxf => (d4H x hxf).mp hx.1, fun hxS => hSF hxS⟩
  obtain ⟨t, K, HB, c, r, hK, hr, a9N, hc, hi, hbase, hmaps, hf, hopen, _⟩ :=
    sph.m8T hR hI.1 heN aVG hW hSW j8
  have hsub : K.space ×ˢ Icc (-r) r ⊆ K.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨J, hJ, hJs⟩ := K.bJ0 hK (by linarith : -r < r)
  have bAO : e5 e c (K.space ×ˢ Icc (-r) r) :=
    hJs ▸ hc.restrict_finite J hJ (hJs.subset.trans hsub)
  have e1C : Topology.IsEmbedding
      (fun z : (K.space ×ˢ Icc (-r) r : Set ((t → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ (fun z => hsub z.property))
  obtain ⟨level, oW, iZP, D', ⟨cjs⟩, eCn, eCo⟩ :=
    ball.iPh sph hI.1.cover hI.1.compatible K hK HB c hr
      bAO e1C hbase (hopen r hr le_rfl)
  let S' : Set X0 := c '' (K.space ×ˢ {level})
  have cV4 : level ∈ Icc (-r) r := by
    rcases oW with rfl | rfl <;> constructor <;> linarith
  have e4Q : S' ⊆ c '' (K.space ×ˢ Icc (-r) r) :=
    image_mono (prod_mono Subset.rfl (singleton_subset_iff.mpr cV4))
  have cRK : c '' (K.space ×ˢ Icc (-r) r) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hmaps hz).1
  have e4R : c '' (K.space ×ˢ Icc (-r) r) ⊆ interior R := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hmaps hz).2
  have eny : S' ⊆ W := e4Q.trans cRK
  have fyc : Disjoint S' (frontier N) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ag8
    have hzt : z.2 = level := hz.2
    exact iZP (hzt.symm.trans ((hf z ⟨hz.1, hzt.symm ▸ cV4⟩).mp ag8))
  have aQt : (R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)}) = F ∪ F' := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact union_comm _ _
  have hmarked : (R ∩ q ⁻¹' {(a : C0)}) ∪ (R ∩ q ⁻¹' {(b : C0)}) ⊆ frontier N := by
    rw [aQt, show frontier N = (N ∩ frontier R) ∪ (F ∪ F') from cW]
    exact subset_union_right
  have kO (x : X0) (hx : x ∈ S') : q x ≠ (a : C0) ∧ q x ≠ (b : C0) := by
    have hxR : x ∈ R := interior_subset (e4R (e4Q hx))
    exact ⟨fun heq => disjoint_left.mp fyc hx (hmarked (Or.inl ⟨hxR, heq⟩)),
      fun heq => disjoint_left.mp fyc hx (hmarked (Or.inr ⟨hxR, heq⟩))⟩
  obtain ⟨iZQ⟩ := cjs.dYb
  have iZR : IsCompact S' := cjs.isCompact.of_isClosed_subset
    (by change IsClosed (c '' (K.space ×ˢ {level}))
        rw [← cjs.frontier_eq]
        exact isClosed_frontier) cjs.aoY
  have afn := AddCircle.m8R p iZR
    iZQ.isConnected q q.continuous.continuousOn
    (fun x hx => (eny hx).2.2.2) a b kO
  exact ⟨D, D', S', ⟨ball⟩, ⟨cjs⟩, bhY, cjs.isCompact,
    eCo.trans (union_subset blO e4R), eCn, ball.aoY.trans eCn,
    eCo.trans (union_subset_union_right D (fun x hx => (cRK hx).2.1)),
    (fun x hx => (eny hx).2.1), afn⟩
end PoincareMT.aY
end
