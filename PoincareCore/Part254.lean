/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import PoincareCore.Part249
import PoincareCore.Part248
local notation:max "Qa" => OpenPartialHomeomorph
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
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
private instance : ConnectedSpace S1 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
variable {v : E3} {g : S2 → E3} {B : Set Real}
private theorem qAn
    (F : Qa (S1 × Real) S2) {a b : Real} (hab : a < b)
    (hsub : univ ×ˢ Icc a b ⊆ F.source) :
    F '' (univ ×ˢ Icc a b) ⊆ closure (F '' (univ ×ˢ Ioo a b)) := by
  have hclosure : closure (univ ×ˢ Ioo a b : Set (S1 × Real)) = univ ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hab.ne]
  have hcont : ContinuousOn F (closure (univ ×ˢ Ioo a b)) := by
    rw [hclosure]
    exact F.continuousOn.mono hsub
  simpa only [hclosure] using hcont.image_closure
private theorem zWK
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    {h : S2 → Real}
    (F : Qa (S1 × Real) S2) {l b u : Real}
    (hFs : F.source = univ ×ˢ Ioo l u)
    (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    (D : adw v g B) (hD : D ∈ L) (hs : D.scale < 0)
    (hld : l < D.center) (hdb : D.center < b) (hbu : b < u)
    {p : S2} (hp : p ∈ D.chart '' sphere (0 : E2) 1)
    (hpF : p ∈ F.target) (aVM : h p = D.center)
    (acP : h =ᶠ[𝓝 p] (fun q => inner Real v (g q))) :
    (F '' (univ ×ˢ Ioo D.center b) ∩ C).Nonempty := by
  classical
  let J : Set (adw v g B) := {E | E ∈ L ∧ E ≠ D}
  let K : Set S2 := ⋃ E ∈ J, E.chart '' closedBall 0 1
  have hfinite : {E : adw v g B | E ∈ L}.Finite := by
    simpa only [List.coe_toFinset] using L.toFinset.finite_toSet
  have hJ : J.Finite := hfinite.subset (fun _ he => he.1)
  have hK : IsClosed K := hJ.isClosed_biUnion (fun E _ =>
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (E.chart.continuousOn.mono E.source)).isClosed)
  have hpK : p ∉ K := by
    simp only [K, mem_iUnion]
    rintro ⟨E, hE, hpE⟩
    exact Set.disjoint_left.mp (hpair.forall hD hE.1 hE.2.symm)
      (image_mono sphere_subset_closedBall hp) hpE
  have zWL : Kᶜ ∩ {z | h z = inner Real v (g z)} ∈ 𝓝 p :=
    Filter.inter_mem (hK.isOpen_compl.mem_nhds hpK) acP
  have hsub : univ ×ˢ Icc D.center b ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hFs ▸ ⟨mem_univ _, hld.trans_le ht.1, ht.2.trans_lt hbu⟩
  have h6M : p ∈ F '' (univ ×ˢ Icc D.center b) := by
    have ht := ju (F.symm p).1 (F.symm p).2 (hFs ▸ F.map_target hpF).2
    rw [F.right_inv hpF, aVM] at ht
    refine ⟨F.symm p, ⟨mem_univ _, ?_⟩, F.right_inv hpF⟩
    rw [← ht]
    exact ⟨le_rfl, hdb.le⟩
  have a4g := qAn F hdb hsub h6M
  obtain ⟨W, hWsub, amu, hpW⟩ := _root_.mem_nhds_iff.mp zWL
  obtain ⟨z, hzW, dP9⟩ := mem_closure_iff.mp a4g W amu hpW
  have hz := hWsub hzW
  refine ⟨z, dP9, ?_⟩
  rw [lP]
  simp only [mem_compl_iff, mem_iUnion]
  rintro ⟨E, hE, hzE⟩
  by_cases heq : E = D
  · subst E
    have hn := mul_neg_of_pos_of_neg (D.f4a hzE) hs
    rw [div_mul_cancel₀ _ D.aIq, ← hz.2] at hn
    obtain ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ := dP9
    rw [ju q t ⟨hld.trans ht.1, ht.2.trans hbu⟩] at hn
    linarith [ht.1]
  · exact hz.1 (mem_iUnion_of_mem E (mem_iUnion_of_mem ⟨hE, heq⟩
      (image_mono ball_subset_closedBall hzE)))
theorem zWz
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) (hclosed : IsClosed C)
    {h : S2 → Real} (hh : Continuous h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    (F : Qa (S1 × Real) S2) {a b l u : Real}
    (hla : l < a) (hbu : b < u)
    (hFs : F.source = univ ×ˢ Ioo l u)
    (ju : ∀ q t, t ∈ Ioo l u → h (F (q, t)) = t)
    (jG : ∀ p ∈ C, a ≤ h p)
    (dTR : ∃ q ∈ C, b < h q)
    (D : adw v g B) (hD : D ∈ L)
    (hDa : a ≤ D.center) (hDb : D.center < b)
    {p : S2} (hp : p ∈ D.chart '' sphere (0 : E2) 1)
    (hpF : p ∈ F.target) :
    D.scale < 0 ∧ F '' (univ ×ˢ Icc D.center b) ⊆ C ∧
      F '' (univ ×ˢ Ioo D.center b) ⊆ interior C := by
  have fq (E : adw v g B) (hE : E ∈ L) :
      E.chart '' sphere (0 : E2) 1 ⊆ C := fun z hz =>
    ((dr8 L hpair lP E hE).superset hz).1
  have aRv (E : adw v g B) (hE : E ∈ L) :
      ∀ z ∈ E.chart '' sphere (0 : E2) 1, h z = E.center :=
    fun z hz => ((acP z (fq E hE hz)).eq_of_nhds).trans
      (E.cv4 z hz)
  have hDc : D.center ∈ Ioo l u := ⟨hla.trans_le hDa, hDb.trans hbu⟩
  have hs : D.scale < 0 := qAh L hpair lP hC hh acP F
    hla hFs ju jG D hD hDc hp hpF
      (by obtain ⟨q, hq, hqh⟩ := dTR; exact ⟨q, hq, hDb.trans hqh⟩)
  let V := F '' (univ ×ˢ Ioo D.center b)
  have hsub : univ ×ˢ Icc D.center b ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hFs ▸ ⟨mem_univ _, hDc.1.trans_le ht.1, ht.2.trans_lt hbu⟩
  have hV : IsPreconnected V :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (F.continuousOn.mono ((Set.prod_mono Subset.rfl Ioo_subset_Icc_self).trans hsub))
  have cW : Disjoint V (frontier C) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩ hz
    rw [eZh L hpair lP] at hz
    simp only [mem_iUnion] at hz
    obtain ⟨E, hE, hzE⟩ := hz
    have hEt : E.center = t := (aRv E hE _ hzE).symm.trans
      (ju q t ⟨hDc.1.trans ht.1, ht.2.trans hbu⟩)
    have hEc : E.center ∈ Ioo l u := hEt ▸ ⟨hDc.1.trans ht.1, ht.2.trans hbu⟩
    have hzF := F.map_source (hsub ⟨mem_univ _, ht.1.le, ht.2.le⟩)
    have hEs : E.scale < 0 := qAh L hpair lP hC hh acP F
      hla hFs ju jG E hE hEc hzE hzF (by
        obtain ⟨y, hy, hyh⟩ := dTR
        exact ⟨y, hy, hEt ▸ ht.2.trans hyh⟩)
    have hbelow := E.qAl hEs hh F hFs
      ju hEc (aRv E hE) hzE hzF (acP _ (fq E hE hzE))
    have c93 := ju (F.symm p).1 (F.symm p).2 (hFs ▸ F.map_target hpF).2
    rw [F.right_inv hpF, aRv D hD p hp] at c93
    have hpE := hbelow (show p ∈ F '' (univ ×ˢ Ioo l E.center) from
      ⟨F.symm p, ⟨mem_univ _, c93 ▸ hDc.1,
        c93 ▸ (hEt ▸ ht.1)⟩, F.right_inv hpF⟩)
    exact (lP ▸ fq D hD hp)
      (mem_iUnion_of_mem E (mem_iUnion_of_mem hE hpE))
  obtain ⟨z, hzV, hzC⟩ := zWK L hpair lP F hFs ju
    D hD hs hDc.1 hDb hbu hp hpF (aRv D hD p hp) (acP p (fq D hD hp))
  have csq : V ⊆ interior C :=
    Poincare.Topology.c3I isOpen_interior hV
      (cW.mono_right frontier_interior_subset)
      ⟨z, hzV, (mem_interior_iff_notMem_frontier hzC).mpr
        (fun hzf => Set.disjoint_left.mp cW hzV hzf)⟩
  exact ⟨hs, (qAn F hDb hsub).trans
    (closure_minimal (csq.trans interior_subset) hclosed), csq⟩
end Poincare.Manifold.kG.adw
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
private instance : Fact (0 < p) := ⟨by norm_num⟩
private theorem ab42
    {E F G X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    {e : ι → Qa X F} {f : E → X} {g : X → G}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) {U : Set X}
    (hmap : MapsTo f K.space U)
    (hg : ∀ i, k7 (g ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' U)) :
    fF (g ∘ f) K.space := by
  apply K.duf hK
  intro x
  obtain ⟨i, J, V, _, hJK, hV, hxV, hVJ, hfJ, aae⟩ := hf.coordinates x
  have hcomp := (hg i).afH aae (by
    intro y hy
    refine ⟨(e i).mapsTo (hfJ hy), ?_⟩
    change (e i).symm (e i (f y)) ∈ U
    rw [(e i).left_inv (hfJ hy)]
    exact hmap (hJK hy))
  have hgf : fF (g ∘ f) J.space := hcomp.congr (by
    intro y hy
    exact congrArg g ((e i).left_inv (hfJ hy)))
  obtain ⟨N, hN, hNJ, hgfN⟩ := hgf
  exact ⟨N, V, hN, hV, hxV, fun y hy => hNJ.symm.subset (hVJ hy), hgfN⟩
private theorem rrT
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph X0 V3) (q : C(X0, C0))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (j : E → X0) (hj : e5 e j K.space)
    {cut a b : ℝ} (ha : cut < a) (hb : b < cut + p)
    (hrange : ∀ z ∈ K.space, q (j z) ∈ AddCircle.nV p a b)
    (hlocal : ∀ i, let A := AddCircle.openPartialHomeomorphCoe p cut
      k7 ((A.symm ∘ q) ∘ (e i).symm)
        ((e i).target ∩ (e i).symm ⁻¹' (q ⁻¹' A.target))) :
    ∃ w : E → ℝ, fF w K.space ∧
      (∀ z ∈ K.space, w z ∈ Icc a b) ∧
      ∀ z ∈ K.space, (w z : C0) = q (j z) := by
  let A := AddCircle.openPartialHomeomorphCoe p cut
  have hsource {t : ℝ} (ht : t ∈ Icc a b) : t ∈ A.source :=
    ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have htarget : MapsTo j K.space (q ⁻¹' A.target) := by
    intro z hz
    obtain ⟨t, ht, heq⟩ := hrange z hz
    change q (j z) ∈ A.target
    rw [← heq]
    exact A.map_source (hsource ht)
  refine ⟨(A.symm ∘ q) ∘ j, ab42 K hK hj htarget hlocal, ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, heq⟩ := hrange z hz
    change A.symm (q (j z)) ∈ Icc a b
    rw [← heq]
    change A.symm (A t) ∈ Icc a b
    rw [A.left_inv (hsource ht)]
    exact ht
  · intro z hz
    exact A.right_inv (htarget hz)
private theorem rrU
    (K B : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    (hBK : B.space ⊆ K.space) (w : V2 → ℝ)
    (hw : fF w B.space)
    {a b : ℝ} (hab : a ≤ b) (hrange : ∀ z ∈ B.space, w z ∈ Icc a b) :
    ∃ v : V2 → ℝ, fF v K.space ∧
      EqOn v w B.space ∧ ∀ z ∈ K.space, v z ∈ Icc a b := by
  obtain ⟨v, hv, aas, _, _⟩ := hw.ds8 K hK hBK isOpen_univ (subset_univ _)
  have hconst (t : ℝ) : fF (fun _ : V2 => t) K.space :=
    ⟨K, hK, rfl, K.wY (ContinuousAffineMap.const ℝ V2 t)⟩
  refine ⟨fun z => max a (min b (v z)), (hconst a).max ((hconst b).min hv), ?_, ?_⟩
  · intro z hz
    change max a (min b (v z)) = w z
    rw [aas hz, min_eq_right (hrange z hz).2, max_eq_right (hrange z hz).1]
  · intro z hz
    exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
theorem ab4L
    {ι κ : Type*} {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (j : V2 → X0) (hj : e5 e j D)
    {cut alpha beta aZj a b : ℝ}
    (aal : cut < alpha) (hab : alpha ≤ beta) (aam : beta < cut + p)
    (ha : aZj < a) (horder : a ≤ b) (hb : b < aZj + p)
    (fO : ∀ z ∈ D, rG phi (j z) ∈
      AddCircle.nV p alpha beta)
    (kJ : ∀ z ∈ D, wM phi (j z) ∈
      AddCircle.nV p a b)
    (theta : C0) (apq : ∀ z ∈ D, aau phi (j z) = theta) :
    let u : C(D, X0) := ⟨fun z => q5 phi (j z),
      (q5 phi).continuous.comp hj.continuousOn.domRestrict⟩
    ∃ (v w : V2 → ℝ) (q : V2 → X0),
      fF v D ∧ fF w D ∧
      (∀ z ∈ D, v z ∈ Icc alpha beta ∧ w z ∈ Icc a b) ∧
      e5 d q D ∧
      (∀ z ∈ D, Q0 (q z) = ((theta, (w z : C0)), (v z : C0))) ∧
      EqOn q (fun z => q5 phi (j z)) Q ∧
      ∃ qD : C(D, X0), (∀ z : D, qD z = q z) ∧
      ∃ H : u.HomotopyRel qD {z : D | (z : V2) ∈ Q},
        ∀ t z, (Q0 (H (t, z))).1.1 = theta ∧
          (Q0 (H (t, z))).2 ∈ AddCircle.nV p alpha beta ∧
          (Q0 (H (t, z))).1.2 ∈ AddCircle.nV p a b := by
  intro u
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    arl (ι := Fin 2)
  let B := K.aVZ D
  have hB : B.faces.Finite := K.a8i _ hK
  have hBQ : B.space = Q := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
      frontier_closedBall _ one_ne_zero]
  have hBK : B.space ⊆ K.space := by
    rw [hBQ, hKD]
    exact sphere_subset_closedBall
  have hjK : e5 e j K.space := hKD.symm ▸ hj
  obtain ⟨v0, hv0, rrV, nau⟩ := rrT e
    (rG phi) K hK j hjK aal aam
    (fun z hz => fO z (hKD.subset hz))
    (fun i => jw.i0N hd cut i)
  obtain ⟨w0, hw0, rrW, nav⟩ := rrT e
    (wM phi) K hK j hjK ha hb
    (fun z hz => kJ z (hKD.subset hz))
    (fun i => kp7 e d hd phi jw aZj i)
  obtain ⟨v, hv, i0K, rrX⟩ := rrU
    K B hK hBK v0 (hv0.restrict B hB hBK) hab (fun z hz => rrV z (hBK hz))
  obtain ⟨w, hw, gdp, rrY⟩ := rrU
    K B hK hBK w0 (hw0.restrict B hB hBK) horder (fun z hz => rrW z (hBK hz))
  let dKl : ℝ := AddCircle.equivIco p 0 theta
  have lX : (dKl : C0) = theta := AddCircle.coe_equivIco
  let q : V2 → X0 := fun z => (0, QuotientAddGroup.mk ![dKl, w z, v z])
  have biv (z : V2) : Q0 (q z) = ((theta, (w z : C0)), (v z : C0)) := by
    change (((dKl : C0), (w z : C0)), (v z : C0)) = _
    rw [lX]
  let linear : (ℝ × ℝ) →L[ℝ] V3 := ContinuousLinearMap.pi
    ![0, ContinuousLinearMap.snd ℝ ℝ ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ]
  let lift : (ℝ × ℝ) →ᴬ[ℝ] ((Fin 0 ⊕ Fin 3) → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
      (fun _ => ℝ)).symm.toContinuousAffineEquiv.toContinuousAffineMap.comp
      ((ContinuousAffineMap.const ℝ (ℝ × ℝ) (0 : Fin 0 → ℝ)).prod
        (linear.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × ℝ) ![dKl, 0, 0]))
  have hq : e5 d q K.space := by
    apply (hd.cxg ((hv.prod_mk hw).postcomp lift)).congr
    intro z hz
    apply Prod.ext
    · rfl
    · apply congrArg QuotientAddGroup.mk
      funext i
      fin_cases i
      · change 0 + dKl = dKl
        exact zero_add _
      · change w z + 0 = w z
        exact add_zero _
      · change v z + 0 = v z
        exact add_zero _
  have hqD : e5 d q D := hKD ▸ hq
  let vc : C(D, ℝ) := ⟨fun z => v z, (hKD ▸ hv.continuousOn).domRestrict⟩
  let wc : C(D, ℝ) := ⟨fun z => w z, (hKD ▸ hw.continuousOn).domRestrict⟩
  let v0c : C(D, ℝ) := ⟨fun z => v0 z, (hKD ▸ hv0.continuousOn).domRestrict⟩
  let w0c : C(D, ℝ) := ⟨fun z => w0 z, (hKD ▸ hw0.continuousOn).domRestrict⟩
  have bj8 : EqOn q (fun z => q5 phi (j z)) Q := by
    intro z hz
    have hzK := hKD.symm.subset (sphere_subset_closedBall hz)
    apply (Q0).injective
    rw [biv, i0K (hBQ.symm.subset hz), gdp (hBQ.symm.subset hz),
      nau z hzK, nav z hzK]
    exact Prod.ext (Prod.ext (apq z (hKD.subset hzK)).symm rfl) rfl
  let qD : C(D, X0) := ⟨fun z => q z, hqD.continuousOn.domRestrict⟩
  let mix (f g : C(D, ℝ)) : C(unitInterval × D, ℝ) :=
    ⟨fun z => (1 - (z.1 : ℝ)) * f z.2 + (z.1 : ℝ) * g z.2, by fun_prop⟩
  let G : C(unitInterval × D, X0) := ⟨fun z => (Q0).symm
    ((theta, ((mix w0c wc z : ℝ) : C0)), ((mix v0c vc z : ℝ) : C0)), by fun_prop⟩
  have czX (t : unitInterval) (z : D) : Q0 (G (t, z)) =
      ((theta, ((mix w0c wc (t, z) : ℝ) : C0)), ((mix v0c vc (t, z) : ℝ) : C0)) :=
    (Q0).apply_symm_apply _
  let H : u.HomotopyRel qD {z : D | (z : V2) ∈ Q} := {
    toFun := G
    continuous_toFun := G.continuous
    map_zero_left := by
      intro z
      apply (Q0).injective
      rw [czX]
      simp only [mix, ContinuousMap.coe_mk, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      change ((theta, ((w0 z : ℝ) : C0)), ((v0 z : ℝ) : C0)) = _
      rw [nau z (hKD.symm.subset z.property), nav z (hKD.symm.subset z.property)]
      exact Prod.ext (Prod.ext (apq z z.property).symm rfl) rfl
    map_one_left := by
      intro z
      apply (Q0).injective
      rw [czX]
      change ((theta, ((mix w0c wc (1, z) : ℝ) : C0)),
        ((mix v0c vc (1, z) : ℝ) : C0)) = Q0 (q z)
      rw [biv]
      simp only [mix, ContinuousMap.coe_mk, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      rfl
    prop' := by
      intro t z hz
      apply (Q0).injective
      change Q0 (G (t, z)) = Q0 (u z)
      rw [czX]
      have hvz : vc z = v0c z := i0K (hBQ.symm.subset hz)
      have hwz : wc z = w0c z := gdp (hBQ.symm.subset hz)
      have hm (f g : C(D, ℝ)) (heq : g z = f z) : mix f g (t, z) = f z := by
        dsimp [mix]
        rw [heq]
        ring
      rw [hm _ _ hwz, hm _ _ hvz]
      change ((theta, ((w0 z : ℝ) : C0)), ((v0 z : ℝ) : C0)) = _
      rw [nau z (hKD.symm.subset z.property), nav z (hKD.symm.subset z.property)]
      exact Prod.ext (Prod.ext (apq z z.property).symm rfl) rfl }
  refine ⟨v, w, q, hKD ▸ hv, hKD ▸ hw, ?_, hqD, fun z _ => biv z, bj8,
    qD, fun _ => rfl, H, ?_⟩
  · intro z hz
    exact ⟨rrX z (hKD.symm.subset hz), rrY z (hKD.symm.subset hz)⟩
  · intro t z
    rw [show H (t, z) = G (t, z) from rfl, czX]
    refine ⟨rfl, ⟨mix v0c vc (t, z), ?_, rfl⟩, ⟨mix w0c wc (t, z), ?_, rfl⟩⟩
    · exact (convex_Icc alpha beta) (rrV z (hKD.symm.subset z.property))
        (rrX z (hKD.symm.subset z.property)) (sub_nonneg.mpr t.property.2) t.property.1
        (by ring)
    · exact (convex_Icc a b) (rrW z (hKD.symm.subset z.property))
        (rrY z (hKD.symm.subset z.property)) (sub_nonneg.mpr t.property.2) t.property.1
        (by ring)
end PoincareMT.aY
end
section
open Set Metric
namespace PoincareMT.aY.acr
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : Fact (0 < p) := ⟨by norm_num⟩
noncomputable def gcP (a b : ℝ) (o8 : b < a + p) :
    Icc a b ≃ₜ AddCircle.nV p a b := by
  have hinj : InjOn (fun t : ℝ => (t : C)) (Icc a b) := by
    intro x hx y hy hxy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show x ∈ Ico a (a + p) from ⟨hx.1, hx.2.trans_lt o8⟩)
      (show y ∈ Ico a (a + p) from ⟨hy.1, hy.2.trans_lt o8⟩)).mp hxy
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn (fun t : ℝ => (t : C)) (Icc a b) hinj)
    (((AddCircle.continuous_mk' p).comp continuous_subtype_val).subtype_mk _)
noncomputable def dJ1 (a b : ℝ)
    (hab : a < b) (o8 : b < a + p) : Icc a b ≃ₜ Icc b (a + p) :=
  (iccHomeoI a b hab).trans
    (unitInterval.symmHomeomorph.trans (iccHomeoI b (a + p) o8).symm)
theorem m7Z (a b : ℝ)
    (hab : a < b) (o8 : b < a + p) (t : Icc a b) :
    (dJ1 a b hab o8 t : ℝ) =
      (a + p - b) * (1 - ((t : ℝ) - a) / (b - a)) + b := rfl
theorem abU1 (a b : ℝ)
    (hab : a < b) (o8 : b < a + p) :
    (dJ1 a b hab o8 ⟨a, le_rfl, hab.le⟩ : ℝ) = a + p := by
  rw [m7Z]
  simp
theorem abU2 (a b : ℝ)
    (hab : a < b) (o8 : b < a + p) :
    (dJ1 a b hab o8 ⟨b, hab.le, le_rfl⟩ : ℝ) = b := by
  rw [m7Z]
  simp [sub_ne_zero.mpr hab.ne']
noncomputable def m70 (a b : ℝ)
    (hab : a < b) (o8 : b < a + p) :
    AddCircle.nV p a b ≃ₜ AddCircle.nV p b (a + p) :=
  (gcP a b o8).symm.trans
    ((dJ1 a b hab o8).trans
      (gcP b (a + p) (by linarith)))
theorem abU3 (a b : ℝ)
    (hab : a < b) (o8 : b < a + p)
    (z : AddCircle.nV p a b)
    (hz : (z : C) = (a : C) ∨ (z : C) = (b : C)) :
    (m70 a b hab o8 z : C) = z := by
  let E := gcP a b o8
  let t := E.symm z
  have ht : ((t : ℝ) : C) = z := congrArg Subtype.val (E.apply_symm_apply z)
  have htI : (t : ℝ) ∈ Ico a (a + p) := ⟨t.property.1, t.property.2.trans_lt o8⟩
  change ((dJ1 a b hab o8 t : ℝ) : C) = z
  rcases hz with hz | hz
  · have hta : (t : ℝ) = a := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI
      (show a ∈ Ico a (a + p) from ⟨le_rfl, by norm_num⟩)).mp (ht.trans hz)
    have hteq : t = ⟨a, le_rfl, hab.le⟩ := Subtype.ext hta
    rw [hteq, abU1, AddCircle.coe_add_period, hz]
  · have htb : (t : ℝ) = b := (AddCircle.coe_eq_coe_iff_of_mem_Ico htI
      (show b ∈ Ico a (a + p) from ⟨hab.le, o8⟩)).mp (ht.trans hz)
    have hteq : t = ⟨b, hab.le, le_rfl⟩ := Subtype.ext htb
    rw [hteq, abU2, hz]
noncomputable def fx1 (phi : C(H, H)) (a b : ℝ)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (hab : a < b) (o8 : b < a + p) :
    ↥(wQ phi a b ∩ frontier R) ≃ₜ
      ↥(wQ phi b (a + p) ∩ frontier R) :=
  (dJ0 phi a b F).trans
    ((Homeomorph.prodCongr (Homeomorph.refl _)
      (m70 a b hab o8)).trans
      (dJ0 phi b (a + p) F).symm)
theorem abU4 (phi : C(H, H)) (a b : ℝ)
    (F : (ContinuousMap.id H).HomotopyRel phi B)
    (hab : a < b) (o8 : b < a + p)
    (x : ↥(wQ phi a b ∩ frontier R))
    (hx : (x : X) ∈ v7 phi (a : C) ∪ v7 phi (b : C)) :
    (fx1 phi a b F hab o8 x : X) = x := by
  let E := dJ0 phi a b F
  let z := E x
  have e4I : (z.2 : C) = (a : C) ∨ (z.2 : C) = (b : C) := by
    let x' : R := ⟨x, a7n phi a b x.property.1⟩
    have hxB : aoO (Fin 1) (Fin 2) L x' ∈ B :=
      (Set.ext_iff.mp (eja (Fin 1) (Fin 2) L) x').mpr
        x.property.2
    have hz : (z.2 : C) = aZi phi (aoO (Fin 1) (Fin 2) L x') :=
      (gcI phi F _ hxB).symm
    rw [hz]
    exact hx.imp ((beJ phi (a : C) x').mp)
      ((beJ phi (b : C) x').mp)
  have nT := abU3 a b hab o8 z.2 e4I
  change ((dJ0 phi b (a + p) F).symm
    (z.1, m70 a b hab o8 z.2) : X) = x
  rw [rnD, nT]
  exact congrArg Subtype.val (E.symm_apply_apply x)
end PoincareMT.aY.acr
end
