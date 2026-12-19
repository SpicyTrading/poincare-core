/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import PoincareCore.Part416
import PoincareCore.Part251
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => AddCircle
local notation:max "Qe" => IsCompact
local notation:max "Qf" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nJ.adag
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C0 C1 : nJ g)
    (U V : TopologicalSpace.Opens M)
    (hV : (V : Set M) = C0.carrier ∪ (U : Set M))
    (fO : C0.carrier ∩ (U : Set M) = C0.j9.carrier)
    (d : V ≃ₜ (⟨C0.carrier, C0.rO⟩ : TopologicalSpace.Opens M))
    (hdisjoint : Disjoint C0.vQ C1.carrier)
    (fq : C1.aa4 ⊆ (V : Set M))
    (y : M) (aMC : y ∈ C1.core)
    (a3k : y ∈ closure (V : Set M)) (aoF : y ∉ (V : Set M)) :
    let W := (V : Set M) ∪ C1.carrier
    C1.aa4 ⊆ (U : Set M) ∧
      C1.j9.carrier ⊆ (U : Set M) ∧
      C1.carrier ∩ (U : Set M) =
        C1.j9.carrier ∪ C1.aa4 ∪
          (C1.core ∩ (U : Set M)) ∧
      C1.carrier \ (U : Set M) = W \ (V : Set M) ∧
      IsCompact (C1.carrier \ (U : Set M)) ∧
      C1.carrier \ (U : Set M) ⊆ C1.core ∧
      y ∈ C1.carrier \ (U : Set M) := by
  classical
  let W : Set M := (V : Set M) ∪ C1.carrier
  have hUV : (U : Set M) ⊆ (V : Set M) := by
    intro x hx
    rw [hV]
    exact Or.inr hx
  have hVU : (V : Set M) \ (U : Set M) = C0.vQ := by
    rw [C0.al8]
    ext x
    constructor
    · intro hx
      have hxC : x ∈ C0.carrier := by
        rcases hV ▸ hx.1 with hxC | hxU
        · exact hxC
        · exact False.elim (hx.2 hxU)
      refine ⟨hxC, ?_⟩
      intro hxE
      have hxCU : x ∈ C0.carrier ∩ (U : Set M) := fO.symm ▸ hxE
      exact hx.2 hxCU.2
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [hV]
        exact Or.inl hx.1
      · intro hxU
        exact hx.2 (fO ▸ (show x ∈ C0.carrier ∩ (U : Set M) from ⟨hx.1, hxU⟩))
  have aJy (x : M) (hxC : x ∈ C1.carrier) (hxV : x ∈ (V : Set M)) :
      x ∈ (U : Set M) := by
    by_contra hxU
    have hxK : x ∈ C0.vQ :=
      hVU ▸ (show x ∈ (V : Set M) \ (U : Set M) from ⟨hxV, hxU⟩)
    exact disjoint_left.mp hdisjoint hxK hxC
  have gcp : C1.aa4 ⊆ (U : Set M) := by
    intro x hx
    exact aJy x (C1.aoY hx) (fq hx)
  obtain ⟨R, hR, ekH, _, ddB, lP, _⟩ :=
    C1.i5A
  let L := C1.epsilon⁻¹
  let f : aZ → ℝ := fun _ => 0
  let q := (R.dD R.center).1
  let S := range (fun v : aZ => R.cO (v, f v))
  let a := R.cO (q, -L / 2)
  let b := R.cO (q, (f q + L) / 2)
  let A := connectedComponentIn Sᶜ a
  let B := connectedComponentIn Sᶜ b
  have hL : 0 < L := inv_pos.mpr C1.epsilon_pos
  have hf : Continuous f := continuous_const
  have avs : ∀ v, f v ∈ Ico (0 : ℝ) C1.epsilon⁻¹ :=
    fun _ => ⟨le_rfl, hL⟩
  have hS : S = C1.aa4 := by
    change range (fun v : aZ => R.cO (v, 0)) = _
    rw [← ddB, R.amF]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨(v, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨v, t⟩, ⟨_, ht⟩, hx⟩
      have ht' : t = 0 := ht
      subst t
      exact ⟨v, hx⟩
  have aH8 := (C1.fzF R hR lP f hf avs).1
  change C1.core ∪ R.cO ''
    {z : e8 | -L < z.2 ∧ z.2 < f z.1} = A at aH8
  have abH : R.cO ''
      {z : e8 | -L < z.2 ∧ z.2 < f z.1} ⊆ C1.core := by
    rintro x ⟨z, hz, rfl⟩
    change -L < z.2 ∧ z.2 < 0 at hz
    have hzs : z ∈ R.acG := by
      rw [d9.acG, ekH]
      exact ⟨mem_univ _, hz.1, hz.2.trans hL⟩
    have hxneg : R.cO z ∈ R.region (-L) 0 := by
      refine ⟨R.acj hzs, ?_⟩
      rw [R.aib hzs]
      exact hz
    exact (show R.cO z ∈ R.carrier ∩ C1.core from lP.symm ▸ hxneg).2
  have kwJ : A = C1.core := by
    apply Subset.antisymm
    · rw [← aH8]
      exact union_subset subset_rfl abH
    · intro x hx
      rw [← aH8]
      exact Or.inl hx
  have feR : closure A = C1.vQ := by
    rw [kwJ, C1.g0T]
  have oW : range (fun v : aZ => R.cO (v, f v)) =
      range (fun v : aZ => R.cO (v, 0)) := rfl
  have hSV : range (fun v : aZ => R.cO (v, f v)) ⊆
      (V : Set M) := by
    change S ⊆ (V : Set M)
    rw [hS]
    exact fq
  obtain ⟨_, _, _, _, _, _, _, hBV, _, _, hcover, biE, _, _, _⟩ :=
    C0.g0O C1 V d R hR lP f hf avs
      R 0 R.dRj oW hSV y aMC a3k aoF
  change closure B ⊆ (V : Set M) at hBV
  change W = closure A ∪ closure B at hcover
  change IsCompact W at biE
  have gf2 : C1.j9.carrier ⊆ (U : Set M) := by
    intro x hx
    have hxW : x ∈ W := Or.inr (C1.aoh hx)
    have eBw : x ∈ closure A ∪ closure B := hcover ▸ hxW
    apply aJy x (C1.aoh hx)
    apply hBV
    rcases eBw with hxA | hxB
    · have hxK : x ∈ C1.vQ := feR ▸ hxA
      rw [C1.al8] at hxK
      exact False.elim (hxK.2 hx)
    · exact hxB
  have hdecomp : C1.carrier =
      C1.j9.carrier ∪ C1.aa4 ∪ C1.core := by
    ext x
    constructor
    · intro hx
      by_cases hxE : x ∈ C1.j9.carrier
      · exact Or.inl (Or.inl hxE)
      have hxK : x ∈ C1.vQ := by
        rw [C1.al8]
        exact ⟨hx, hxE⟩
      by_cases hxc : x ∈ C1.core
      · exact Or.inr hxc
      apply Or.inl
      apply Or.inr
      rw [← C1.aFw]
      refine ⟨subset_closure hxK, ?_⟩
      intro hxi
      apply hxc
      rwa [C1.ar6]
    · rintro ((hx | hx) | hx)
      · exact C1.aoh hx
      · exact C1.aoY hx
      · exact C1.cdJ hx
  have adq : C1.carrier ∩ (U : Set M) =
      C1.j9.carrier ∪ C1.aa4 ∪ (C1.core ∩ (U : Set M)) := by
    ext x
    constructor
    · intro hx
      rcases hdecomp ▸ hx.1 with (hxE | hxS) | hxc
      · exact Or.inl (Or.inl hxE)
      · exact Or.inl (Or.inr hxS)
      · exact Or.inr ⟨hxc, hx.2⟩
    · rintro ((hxE | hxS) | ⟨hxc, hxU⟩)
      · exact ⟨C1.aoh hxE, gf2 hxE⟩
      · exact ⟨C1.aoY hxS, gcp hxS⟩
      · exact ⟨C1.cdJ hxc, hxU⟩
  have hdiff : C1.carrier \ (U : Set M) = W \ (V : Set M) := by
    ext x
    constructor
    · intro hx
      exact ⟨Or.inr hx.1, fun hxV => hx.2 (aJy x hx.1 hxV)⟩
    · rintro ⟨hxW, hxV⟩
      rcases hxW with hxV' | hxC
      · exact False.elim (hxV hxV')
      · exact ⟨hxC, fun hxU => hxV (hUV hxU)⟩
  have hcompact : IsCompact (C1.carrier \ (U : Set M)) := by
    rw [hdiff]
    exact biE.diff V.isOpen
  have aso : C1.carrier \ (U : Set M) ⊆ C1.core := by
    intro x hx
    rcases hdecomp ▸ hx.1 with (hxE | hxS) | hxc
    · exact False.elim (hx.2 (gf2 hxE))
    · exact False.elim (hx.2 (gcp hxS))
    · exact hxc
  exact ⟨gcp, gf2, adq, hdiff, hcompact, aso,
    C1.cdJ aMC, fun hyU => aoF (hUV hyU)⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
theorem avV.adbf :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (H : avV g),
      H.epsilon ≤ oB →
      ∀ (seed : nJ g), seed ∈ H.caps → ∀ (x : M), x ∈ seed.core →
      ∀ (C0 : nJ g), C0 ∈ H.caps → x ∈ C0.core →
      ¬ connectedComponent x ⊆ C0.carrier →
      ∀ (C1 : nJ g), C1 ∈ H.caps →
      (C0.carrier \ C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ ⊆ C1.core) →
      C0.bBD x + ENNReal.ofReal
        ((9 / 10) * H.epsilon⁻¹ *
          (H.aan * seed.connection.aF x) ^ (-1 / 2 : ℝ)) ≤
        C1.bBD x := by
  classical
  obtain ⟨oB, hpos, hcap, bsp⟩ :=
    avV.adbg.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H hH seed aqD x ekG C0 hC0 hx0 kZ C1 hC1 j8
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  let L := H.epsilon⁻¹
  let P0 := C0.j9.region (L / 2) L
  let D0 := C0.carrier \ P0
  have e6h : x ∈ C0.vQ := by
    rw [C0.ar6] at hx0
    exact interior_subset hx0
  have hxD : x ∈ D0 := by
    rw [C0.al8] at e6h
    exact ⟨e6h.1, fun hxP => e6h.2 hxP.1⟩
  have hx1 : x ∈ C1.core := j8 hxD
  have hxK1 : x ∈ interior C1.vQ := by
    rwa [← C1.ar6]
  have aB9 : IsClosed C1.vQ := C1.aCB.isClosed
  by_cases hsub : C0.carrier ⊆ C1.vQ
  · have aga : x ∈ interior C0.carrier := by
      rw [C0.rO.interior_eq]
      exact C0.cdJ hx0
    have hw := C1.rPL aga (closure_minimal hsub aB9)
    rw [H.aPS C1 hC1] at hw
    change C0.bBD x + ENNReal.ofReal
      (2 * L * C1.j9.scale * Real.sqrt (1 - H.epsilon)) ≤
        C1.bBD x at hw
    let h0 := (H.aan * seed.connection.aF x) ^ (-1 / 2 : ℝ)
    have hscalar : C1.connection.aF x = seed.connection.aF x := by
      unfold aO.aF aO.e4
      simp_rw [C1.connection.eO5 seed.connection x]
    have jg := C1.rP0 (C1.cdJ hx1)
      (H.bFU C1 hC1)
    rw [hscalar] at jg
    change h0 ≤ C1.j9.scale at jg
    have hL : 0 < L := inv_pos.mpr H.epsilon_pos
    have hs : (9 / 10 : ℝ) ≤ Real.sqrt (1 - H.epsilon) :=
      Real.le_sqrt_of_sq_le (by nlinarith [hH.trans hcap])
    have aed : (9 / 10 : ℝ) * L * h0 ≤
        2 * L * C1.j9.scale * Real.sqrt (1 - H.epsilon) := by
      calc
        (9 / 10 : ℝ) * L * h0 ≤ (9 / 10) * L * C1.j9.scale :=
          mul_le_mul_of_nonneg_left jg (by positivity)
        _ ≤ (9 / 5) * L * C1.j9.scale :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (9 / 10 : ℝ) ≤ 9 / 5) hL.le)
            C1.j9.iO.le
        _ = (2 * L * C1.j9.scale) * (9 / 10) := by ring
        _ ≤ 2 * L * C1.j9.scale * Real.sqrt (1 - H.epsilon) :=
          mul_le_mul_of_nonneg_left hs
            (mul_nonneg (mul_nonneg (by norm_num) hL.le) C1.j9.iO.le)
    exact (add_le_add le_rfl (ENNReal.ofReal_le_ofReal aed)).trans hw
  · have cW : (C0.carrier ∩ frontier C1.vQ).Nonempty := by
      by_contra hnone
      have hcover : C0.carrier ⊆ interior C1.vQ ∪ C1.vQᶜ := by
        intro z hz
        by_cases hzK : z ∈ C1.vQ
        · left
          by_contra hzI
          exact hnone ⟨z, hz, subset_closure hzK, hzI⟩
        · exact Or.inr hzK
      rcases C0.ekD.isPreconnected.subset_or_subset
        isOpen_interior aB9.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) hcover with h | h
      · exact hsub (h.trans interior_subset)
      · exact h (C0.cdJ hx0) (interior_subset hxK1)
    obtain ⟨p, hp0, ah0⟩ := cW
    have hpP : p ∈ P0 := by
      by_contra hp
      have hp1 := j8 (show p ∈ D0 from ⟨hp0, hp⟩)
      rw [C1.ar6] at hp1
      exact ah0.2 hp1
    have feC : p ∈ closure C1.j9.carrier := by
      rw [C1.aFw, C1.a87] at ah0
      exact frontier_subset_closure ah0.2
    obtain ⟨z, hzP, fui⟩ := mem_closure_iff.mp feC P0
      (C0.j9.a5F _ _) hpP
    exact bsp H hH seed aqD x ekG C0 hC0 hx0 kZ C1 hC1 j8
      ⟨z, hzP.1, fui⟩
theorem avV.ac7C :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qb M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
      {g : RiemannianMetric 3 M}, ∀ (H : avV g),
      H.epsilon ≤ oB →
      ∀ (x : M), x ∈ H.X → (∃ C ∈ H.caps, x ∈ C.core) →
      (∃ C ∈ H.caps, ∃ hX : H.X ⊆ C.carrier,
        l4F g H (.dCc C hX)) ∨
      (∃ C0 ∈ H.caps, x ∈ C0.core ∧
        ∀ C1 ∈ H.caps,
          ¬ (C0.carrier \ C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ ⊆
            C1.core)) := by
  classical
  obtain ⟨oB, hpos, hcap, bsp⟩ :=
    avV.adbf.{u}
  refine ⟨oB, hpos, hcap, ?_⟩
  intro M _ _ _ _ _ _ g H hH x hx aqD
  obtain ⟨seed, aqD, ekG⟩ := aqD
  let delta := (9 / 10 : ℝ) * H.epsilon⁻¹ *
    (H.aan * seed.connection.aF x) ^ (-1 / 2 : ℝ)
  have hd : 0 < delta := mul_pos
    (mul_pos (by norm_num) (inv_pos.mpr H.epsilon_pos))
    (Real.rpow_pos_of_pos (mul_pos H.axN
      (seed.ahx x (seed.cdJ ekG))) _)
  by_cases af9 : ∃ C ∈ H.caps, H.X ⊆ C.carrier
  · obtain ⟨C, hC, hX⟩ := af9
    exact Or.inl ⟨C, hC, hX, H.aPS C hC, H.bFU C hC⟩
  · have kZ : ∀ C ∈ H.caps, x ∈ C.core → ¬ connectedComponent x ⊆ C.carrier := by
      intro C hC _ hK
      exact af9 ⟨C, hC, (H.bho.subset_connectedComponent hx).trans hK⟩
    obtain ⟨C0, hC0, hx0, hfinite, hmax⟩ :=
      H.adbi ⟨seed, aqD, ekG⟩ kZ hd
    refine Or.inr ⟨C0, hC0, hx0, ?_⟩
    intro C1 hC1 j8
    have e6h : x ∈ C0.vQ := by
      rw [C0.ar6] at hx0
      exact interior_subset hx0
    have hxD : x ∈ C0.carrier \
        C0.j9.region (H.epsilon⁻¹ / 2) H.epsilon⁻¹ := by
      rw [C0.al8] at e6h
      exact ⟨e6h.1, fun hxP => e6h.2 hxP.1⟩
    have hx1 : x ∈ C1.core := j8 hxD
    have hg := bsp H hH seed aqD x ekG C0 hC0 hx0
      (kZ C0 hC0 hx0) C1 hC1 j8
    change C0.bBD x + ENNReal.ofReal delta ≤ C1.bBD x at hg
    have hr := ENNReal.toReal_mono (hfinite C1 hC1 hx1).2.ne hg
    rw [ENNReal.toReal_add (hfinite C0 hC0 hx0).2.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hd.le] at hr
    exact (not_lt_of_ge hr) (hmax C1 hC1 hx1)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 800000
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M25.abJ
theorem bnP.ac87
    {M : Type u} [Qb M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [T3Space M] {g : RiemannianMetric 3 M}
    (C : bnP g) (U : Set M)
    (dQ : Qa M M)
    (hsource : dQ.source = U) (htarget : dQ.target = C.carrier)
    (hsmooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ dQ U)
    (yQ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ dQ.symm C.carrier) :
    ∃ B : bnP g,
      B.carrier = U ∧ B.epsilon = C.epsilon ∧
        B.aqJ = C.aqJ ∧ B.puncture = C.puncture := by
  classical
  have hUopen : IsOpen U := hsource ▸ dQ.open_source
  have bWQ : dQ.symm.source = C.carrier := htarget
  have addi : dQ.symm.target = U := hsource
  have hmap {x : M} (hx : x ∈ U) : dQ x ∈ C.carrier :=
    htarget ▸ dQ.map_source (hsource.symm ▸ hx)
  have hsymm {y : M} (hy : y ∈ C.carrier) : dQ.symm y ∈ U :=
    hsource ▸ dQ.map_target (htarget.symm ▸ hy)
  have hleft {x : M} (hx : x ∈ U) : dQ.symm (dQ x) = x :=
    dQ.left_inv (hsource.symm ▸ hx)
  have hright {y : M} (hy : y ∈ C.carrier) : dQ (dQ.symm y) = y :=
    dQ.right_inv (htarget.symm ▸ hy)
  have himage : dQ.symm '' C.carrier = U := by
    rw [← htarget, dQ.symm_image_target_eq_source, hsource]
  have hinj : InjOn dQ.symm C.carrier := bWQ ▸ dQ.symm.injOn
  have npB {A : Set M} (hA : A ⊆ C.carrier) :
      dQ.symm '' (C.carrier \ A) = U \ dQ.symm '' A := by
    rw [hinj.image_sdiff_subset hA, himage]
  have rQ8 {A : Set M} (hA : A ⊆ C.carrier) :
      dQ.symm '' A ⊆ dQ.symm.target := by
    rintro y ⟨x, hx, rfl⟩
    exact dQ.symm.map_source (bWQ.symm ▸ hA hx)
  have rQ9 {A : Set M} (hA : A ⊆ C.carrier) :
      dQ.symm.IsImage A (dQ.symm '' A) := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [bWQ, inter_eq_right.mpr hA]
    exact (inter_eq_right.mpr (rQ8 hA)).symm
  let e : Qa e8 M := C.aB4.trans dQ.symm
  have aMX : e.source = univ ×ˢ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹ := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_source, bWQ, ← C.c6o]
    apply inter_eq_left.mpr
    intro z hz
    exact C.b8n (C.aB4.map_source hz)
  have ctM : e.target = dQ.symm '' C.aB4.target := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_target'', bWQ,
      inter_eq_right.mpr C.b8n]
  have npC : e.target ⊆ U := by
    rw [ctM]
    rintro y ⟨x, hx, rfl⟩
    exact hsymm (C.b8n hx)
  have dkA : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e e.source := by
    have h := yQ.comp C.ggn
      (fun z hz => C.b8n (C.aB4.map_source hz))
    simpa only [e, OpenPartialHomeomorph.coe_trans, Function.comp_def,
      C.c6o, ← aMX] using h
  have eJd : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      e.symm e.target := by
    have h := C.ggo.comp (hsmooth.mono npC)
      (fun x hx => by
        change x ∈ (C.aB4.trans dQ.symm).target at hx
        rw [OpenPartialHomeomorph.trans_target] at hx
        exact hx.2)
    simpa only [e, OpenPartialHomeomorph.coe_trans_symm,
      OpenPartialHomeomorph.symm_symm, Function.comp_def] using h
  have htail (s : ℝ) : e.aJZ C.epsilon⁻¹ s =
      dQ.symm '' C.aB4.aJZ C.epsilon⁻¹ s := by
    simp only [OpenPartialHomeomorph.aJZ, e,
      OpenPartialHomeomorph.coe_trans, image_comp]
  have hcompact (s : ℝ) (hs : s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
      Qe (U \ e.aJZ C.epsilon⁻¹ s) := by
    have hsub := (C.aB4.g06 C.c6o hs.1).trans
      C.b8n
    rw [htail, ← npB hsub]
    exact (C.i6k s hs).image_of_continuousOn
      (yQ.continuousOn.mono sdiff_subset)
  have ahw (s : ℝ) (hs : s ∈ Ioo (-C.epsilon⁻¹) C.epsilon⁻¹) :
      let T := e.aJZ C.epsilon⁻¹ s
      let K := U \ T
      let V := (dQ.symm '' C.vQ) ∪
        e '' (univ ×ˢ Ioo (-C.epsilon⁻¹) s)
      let S := e '' (univ ×ˢ ({s} : Set ℝ))
      K ⊆ U ∧ IsOpen V ∧ closure V = K ∧ interior K = V ∧
        frontier V = S ∧ frontier K = S ∧ frontier U ⊆ closure T := by
    dsimp only
    let T0 := C.aB4.aJZ C.epsilon⁻¹ s
    let K0 := C.carrier \ T0
    let V0 := C.vQ ∪ C.aB4 '' (univ ×ˢ Ioo (-C.epsilon⁻¹) s)
    let S0 := C.aB4 '' (univ ×ˢ ({s} : Set ℝ))
    have hT0 : T0 ⊆ C.carrier :=
      (C.aB4.g06 C.c6o hs.1).trans
        C.b8n
    have hK0 : K0 ⊆ C.carrier := sdiff_subset
    have j8 := C.kw0 s hs
    have hVopen : IsOpen V0 := j8.2.1
    have eNa : closure V0 = K0 := j8.2.2.1
    have npD : interior K0 = V0 := j8.2.2.2.1
    have addj : frontier V0 = S0 := j8.2.2.2.2.1
    have addk : frontier K0 = S0 := j8.2.2.2.2.2.1
    have hVK : V0 ⊆ K0 := eNa ▸ subset_closure
    have hV0 : V0 ⊆ C.carrier := hVK.trans hK0
    have hS0 : S0 ⊆ C.carrier := by
      rintro y ⟨z, hz, rfl⟩
      apply C.b8n
      apply C.aB4.map_source
      rw [C.c6o]
      exact ⟨mem_univ _, (mem_singleton_iff.mp hz.2).symm ▸ hs⟩
    have hKcompact : Qe K0 := C.i6k s hs
    have aB9 : IsClosed (dQ.symm '' K0) :=
      (hKcompact.image_of_continuousOn (yQ.continuousOn.mono hK0)).isClosed
    have aWm := rQ8 hK0
    have esZ := rQ9 hV0
    have bn3 := rQ9 hK0
    have addm : IsOpen (dQ.symm '' V0) :=
      dQ.symm.isOpen_image_of_subset_source hVopen (bWQ.symm ▸ hV0)
    have hclosure : closure (dQ.symm '' V0) = dQ.symm '' K0 := by
      refine Subset.antisymm (closure_minimal (image_mono hVK) aB9) ?_
      rintro y ⟨x, hx, rfl⟩
      exact (esZ.closure.apply_mem_iff (bWQ.symm ▸ hK0 hx)).2
        (eNa.symm ▸ hx)
    have hinterior : interior (dQ.symm '' K0) = dQ.symm '' V0 := by
      have h := bn3.interior.image_eq
      rw [npD, inter_eq_right.mpr (bWQ.symm ▸ hV0),
        inter_eq_right.mpr (interior_subset.trans aWm)] at h
      exact h.symm
    have a80 : frontier (dQ.symm '' V0) = dQ.symm '' S0 := by
      have hsub : frontier (dQ.symm '' V0) ⊆ dQ.symm.target := by
        apply frontier_subset_closure.trans
        rw [hclosure]
        exact aWm
      have h := esZ.frontier.image_eq
      rw [addj, inter_eq_right.mpr (bWQ.symm ▸ hS0),
        inter_eq_right.mpr hsub] at h
      exact h.symm
    have aHS : frontier (dQ.symm '' K0) = dQ.symm '' S0 := by
      have hsub : frontier (dQ.symm '' K0) ⊆ dQ.symm.target := by
        apply frontier_subset_closure.trans
        rw [aB9.closure_eq]
        exact aWm
      have h := bn3.frontier.image_eq
      rw [addk, inter_eq_right.mpr (bWQ.symm ▸ hS0),
        inter_eq_right.mpr hsub] at h
      exact h.symm
    have bQc : U \ e.aJZ C.epsilon⁻¹ s = dQ.symm '' K0 := by
      rw [htail, ← npB hT0]
    have hVeq : (dQ.symm '' C.vQ) ∪
        e '' (univ ×ˢ Ioo (-C.epsilon⁻¹) s) = dQ.symm '' V0 := by
      simp only [e, V0, OpenPartialHomeomorph.coe_trans, image_comp, image_union]
    have ev8 : e '' (univ ×ˢ ({s} : Set ℝ)) = dQ.symm '' S0 := by
      simp only [e, S0, OpenPartialHomeomorph.coe_trans, image_comp]
    have hKU : dQ.symm '' K0 ⊆ U := addi ▸ aWm
    have hTU : e.aJZ C.epsilon⁻¹ s ⊆ U :=
      (e.g06 aMX hs.1).trans npC
    have hUnion : U = (dQ.symm '' K0) ∪ e.aJZ C.epsilon⁻¹ s := by
      rw [← bQc]
      ext x
      constructor
      · intro hx
        by_cases ht : x ∈ e.aJZ C.epsilon⁻¹ s
        · exact Or.inr ht
        · exact Or.inl ⟨hx, ht⟩
      · rintro (hx | hx)
        · exact hx.1
        · exact hTU hx
    have drn : closure U =
        (dQ.symm '' K0) ∪ closure (e.aJZ C.epsilon⁻¹ s) := by
      conv_lhs => rw [hUnion]
      rw [closure_union, aB9.closure_eq]
    refine ⟨sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hVeq]
      exact addm
    · rw [hVeq, bQc]
      exact hclosure
    · rw [bQc, hVeq]
      exact hinterior
    · rw [hVeq, ev8]
      exact a80
    · rw [bQc, ev8]
      exact aHS
    · intro x hx
      change x ∈ closure U \ interior U at hx
      rw [drn, hUopen.interior_eq] at hx
      rcases hx.1 with hxK | hxT
      · exact (hx.2 (hKU hxK)).elim
      · exact hxT
  let model : aRl C.aqJ C.puncture U :=
    { model := C.aIN.model
      az6 := C.aIN.az6
      aEV := C.aIN.aEV
      aKT := C.aIN.aKT
      aXi := C.aIN.aXi
      aZO := C.aIN.aZO
      forward := fun x => C.aIN.forward (dQ x)
      inverse := fun y => dQ.symm (C.aIN.inverse y)
      auh := fun y => hsymm (C.aIN.auh y)
      tA := by
        intro x hx
        rw [C.aIN.tA _ (hmap hx), hleft hx]
      z7 := by
        intro y
        rw [hright (C.aIN.auh y), C.aIN.z7]
      aa6 := by
        let _i1 := C.aIN.az6
        let _i2 := C.aIN.aEV
        let _i3 := C.aIN.aKT
        exact C.aIN.aa6.comp hsmooth (fun _ hx => hmap hx)
      yF := by
        let _i1 := C.aIN.az6
        let _i2 := C.aIN.aEV
        let _i3 := C.aIN.aKT
        exact yQ.comp C.aIN.yF
          (fun y _ => C.aIN.auh y) }
  refine ⟨{
    epsilon := C.epsilon
    epsilon_pos := C.epsilon_pos
    carrier := U
    rO := hUopen
    puncture := C.puncture
    aqJ := C.aqJ
    aIN := model
    aB4 := e
    c6o := aMX
    b8n := npC
    ggn := dkA
    ggo := eJd
    vQ := dQ.symm '' C.vQ
    aCB := C.aCB.image_of_continuousOn
      (yQ.continuousOn.mono (C.al8 ▸ sdiff_subset))
    al8 := ?_
    i6k := hcompact
    kw0 := ahw
    core := dQ.symm '' C.core
    aA1 := C.aA1.image _
    aUF := image_mono C.aUF
    fzJ := ?_ }, rfl, rfl, rfl, rfl⟩
  · rw [ctM, C.al8,
      npB C.b8n]
  · rw [← himage]
    exact C.fzJ.image _ yQ.continuousOn
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp.a8d
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zMS
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M)
    {p : S2} (hp : p ∈ interior P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (hunique : ∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source)
    (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (het : e.target ⊆ interior P.core)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    ∃ data : ayn M P p e,
      let d := data.toalJ
      ∃ (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
        (K : Set E2) (χ : Real → Real),
        (∀ z x, Φ 0 z x = x) ∧
        ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2) ∧
        ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2) ∧
        IsCompact K ∧ (∀ t z x, x ∉ K → Φ t z x = x) ∧
        ContDiff Real ∞ χ ∧ (∀ z ∈ d.I, χ z = 1) ∧
        (∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z) ∧
        (∀ i, ayP Φ 1 '' (d.C i ∩ d.aKX) =
          d.awq i ∩ d.aqh) ∧
        ∃ ρ > 0, ∃ U : Set E3, IsOpen U ∧ agC ρ ⊆ e.source ∧
          (∀ x ∈ agC ρ,
            (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
          (d.flatten ∘ g ∘ e) '' agC ρ ⊆ U ∧
          ∀ t, EqOn (ayP Φ t) id U := by
  exact Planar.zMT {
    reduction := M
    leaf := g
    iH7 := hg
    path := P
    protects := hP
    eYG := adJ
    j6G := hp
    critical := hc
    unique := hunique
    chart := e
    cvM := he0
    gOg := hep
    a4n := he
    j6H := hei
    cC9 := het
    form := zF }
theorem j7G
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    {P : amr (M.v : E3) (fun p => M.D (f p)) g}
    {p : S2} {e : Qa E2 S2}
    (data : ayn M P p e)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (K : Set E2) (χ : Real → Real)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (hK : Qe K)
    (hfix : ∀ t z x, x ∉ K → Φ t z x = x)
    (hχ : ContDiff Real ∞ χ)
    (awy : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
      data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∀ H₁ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, H₁ y = ayP Φ (χ (y 2)) y) →
      ∃ H₂ : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        EqOn H₂ id data.toalJ.aqh ∧
        ∀ i, H₂ '' (H₁ '' data.toalJ.C i) =
          data.toalJ.awq i := by
  exact af4.zMU M hg data Φ K χ hzero hΦ hΦinv hK hfix hχ awy
    apm ae0
end Poincare.Manifold.kG.ahp.a8d
end
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aA6.qNJ
    {X E F α β κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {e : α → Qa X V3} {R C T : Set X} {f : X → E}
    (c : aA6 e R κ) (d : aA6 e R (Option κ))
    (bwI : ∀ j : κ × Bool, d.ports (some j.1,j.2) = c.ports j)
    (hdc : d.carrier ⊆ c.carrier) (hC : IsClosed C) (hCd : C ⊆ d.carrier)
    (hm : aE2 e f C)
    (cW : frontier C = ⋃ j : {j : Option κ × Bool // d.ports j ⊆ C}, d.ports j)
    (side : Bool) (aOl : d.ports (none,side) ⊆ C)
    (atY : Disjoint (d.ports (none,!side)) C)
    (raw : eBo e c.carrier T (d.collar none)
      (fun b => d.ports (none,b)))
    (K : SimplicialComplex ℝ E) (g : E → X)
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hreal : ∀ x ∈ R, f x ∈ K.space ∧ g (f x) = x)
    (phi : X → F) (jw : Continuous phi)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (bfy : InjOn phi c.carrier) (caps : κ × Bool → Set F)
    (adJ : ∀ j, c8 V3 (caps j) (phi '' c.ports j))
    (kS : ∀ j, caps j ∩ phi '' c.carrier = phi '' c.ports j)
    (cU8 : Pairwise fun j k => Disjoint (caps j) (caps k))
    {W : Set F} (hDW : phi '' c.carrier ∪ ⋃ j, caps j ⊆ W)
    (atlas : β → Qa W V3)
    (hcover : ∀ x, ∃ i, x ∈ (atlas i).source)
    (lV : ∀ i j, (atlas i).symm.trans (atlas j) ∈ jz V3)
    (hrep : ∀ i, ∃ (Q : Set F) (g : F → V3), fF g Q ∧
      ∀ x ∈ (atlas i).source, (x : F) ∈ Q ∧ atlas i x = g x)
    (G : W ≃ₜ W) {V S : Set W}
    (hVD : V ⊆ (Subtype.val : W → F) ⁻¹' (phi '' c.carrier ∪ ⋃ j, caps j))
    (hfix : EqOn G id Vᶜ)
    (hG : ∀ i j, (atlas i).symm.trans (G.symm.toOpenPartialHomeomorph.trans (atlas j)) ∈
      jz V3)
    (himage : phi '' T = (Subtype.val : W → F) '' (G '' S)) :
    ∃ A : Set W, A ⊆ (Subtype.val : W → F) ⁻¹' (phi '' c.carrier ∪ ⋃ j, caps j) ∧
      Nonempty (adW atlas A S) := by
  obtain ⟨hball,hsub⟩ := c.aaKP d bwI hdc hC hCd
    hm cW side aOl atY K g hg hgi hreal phi aDI bfy caps adJ kS cU8
  have lU : closure (d.collar none) ⊆ interior c.carrier :=
    raw.mDk.subset.trans raw.closedInterior
  have nZ := c.aaK2 d hCd lU side aOl
    atY phi bfy (hCd.trans hdc) caps kS
  obtain ⟨A,hA,⟨ball⟩,_,_⟩ := raw.aaKF phi jw aDI bfy
    subset_union_left hDW atlas hcover lV hrep side hball hsub nZ
  have fq : (Subtype.val : W → F) ⁻¹' (phi '' T) = G '' S := by
    rw [himage,preimage_image_eq _ Subtype.val_injective]
  rw [fq] at ball
  exact ball.mJ2 G hA hVD hfix hcover hG
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem qLO
    {X E A ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qc A] [Qf ℝ A] [FiniteDimensional ℝ A]
    {e : ι → Qa X V3} {R K : Set X} {j : V2 → X}
    (P : uY e (R ∩ (interior K)ᶜ) j)
    (hR : Qe R) (hRc : IsConnected R) (he : j3 e R)
    (hK : j3 e K) (hKc : IsConnected K) (hKR : K ⊆ interior R)
    (B : Bool → Set X) (sB : ∀ b, oG e (B b))
    (avM : Disjoint (B false) (B true)) (aHS : frontier K = B false ∪ B true)
    (cQ : MapsTo P.map (Disk ×ˢ Icc (-1 : ℝ) 1) (interior R))
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (bjI : j3 e (K ∪ P.wR))
    (bbm : frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy)
    (hopen : IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw))
    (N : SimplicialComplex ℝ A) (hN : N.faces.Finite) (c : A × ℝ → X)
    (hc : e5 e c (N.space ×ˢ Icc (-1 : ℝ) 1))
    (hci : InjOn c (N.space ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (hεle : ε ≤ 1)
    (bQc : K = c '' (N.space ×ˢ Icc (-ε) ε))
    (aUp : ∀ a, B a = c '' (N.space ×ˢ {if a then ε else -ε}))
    (f : X → E) (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ i, k7 (f ∘ (e i).symm) (e i).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x)
    (hno : ank e f (R ∩ (interior K)ᶜ)) :
    ∃ (owner b : Bool) (k q : Bool → Set V3)
      (t : ∀ a, oG e (((sB owner).map '' k a) ∪ P.adB a))
      (U : Set X) (W : U ≃ₜ (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)))
      (σ : P3 × ℝ → X),
      (∀ d, P.map '' (Rim ×ˢ J) ⊆ B d ↔ d = owner) ∧
      (∀ a, c8 (ℝ × ℝ) (k a) (q a) ∧ k a ⊆ Sphere ∧
        c8 (ℝ × ℝ) (Sphere \ (k a \ q a)) (q a) ∧
        (sB owner).map '' q a = P.aw0 a ∧
        ((sB owner).map '' k a) ∩ P.wR = (sB owner).map '' q a) ∧
      Disjoint ((sB owner).map '' k true) ((sB owner).map '' k false) ∧
      (((sB owner).map '' k true) ∪ ((sB owner).map '' k false)) ∪
        (P.map '' (Rim ×ˢ J)) = B owner ∧
      (∀ a, EqOn (t a).map (sB owner).map (k a) ∧
        (t a).map '' (Sphere \ (k a \ q a)) = P.adB a) ∧
      e5 e σ (frontier (aqr 1) ×ˢ I) ∧
      (∀ z : (frontier (aqr 1) ×ˢ I : Set (P3 × ℝ)), σ z = (W.symm z : X)) ∧
      Qe U ∧ j3 e U ∧ U ⊆ K ∪ P.wR ∧
      (((sB owner).map '' k b) ∪ P.adB b) ⊆ frontier U ∧
      (∀ x : U, (x : X) ∈ (((sB owner).map '' k b) ∪ P.adB b) ↔
        (W x : P3 × ℝ).2 = if b then (1 : ℝ) else 0) ∧
      ank e f (R ∩ (interior U)ᶜ) := by
  obtain ⟨owner,F,aen,k,q,C,hF,hFi,hFK,htop,acR,ayR,
      _,_,_,hk,hkdis,hcover,bJL⟩ :=
    P.aal9 B sB hR he (hKR.trans interior_subset)
      avM rfl aHS cQ a0V N hN c hc hci hε hεle bQc aUp
  have hk' (b : Bool) : c8 (ℝ × ℝ) (k b) (q b) ∧ k b ⊆ Sphere ∧
      (sB owner).map '' q b = P.aw0 b ∧
      ((sB owner).map '' k b) ∩ (P.map '' (Rim ×ˢ J)) = (sB owner).map '' q b :=
    ⟨(hk b).1,(hk b).2.1,(hk b).2.2.2.1,(hk b).2.2.2.2⟩
  obtain ⟨b,hnew⟩ := P.aama
    hR hRc he hK hKc hKR B sB avM aHS cQ a0V bjI bbm hopen
    owner k q ayR hk' (fun b => (hk b).2.2.1) hkdis hcover
    F hF hFi hFK htop acR (fun b => by
      obtain ⟨W,σ,hσ,aBp,hmark,f5D,cW⟩ := bJL b
      exact ⟨(F '' C b) ∪ P.adB b,W,σ,hσ,aBp,hmark,f5D,cW⟩)
    f L g hf hg hgi hreal hno
  obtain ⟨t,ht⟩ := P.mDe B sB he.compatible hK.closed
    aHS a0V owner ((ayR owner).mpr rfl) k q (fun a =>
      ⟨(hk a).1,(hk a).2.1,(hk a).2.2.1,(hk a).2.2.2.1⟩)
  obtain ⟨W,σ,hσ,aBp,_,f5D,cW⟩ := bJL b
  let U := (F '' ((Sphere \ (k b \ q b)) ×ˢ I)) ∪ P.wR
  have hUc : Qe U :=
    (((hk b).2.2.1.isCompact.prod isCompact_Icc).image_of_continuousOn
      (hF.continuousOn.mono (prod_mono sdiff_subset subset_rfl))).union
      (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hUsub : U ⊆ K ∪ P.wR := union_subset_union
    ((image_mono (prod_mono sdiff_subset subset_rfl)).trans hFK.subset) subset_rfl
  have aoW : P.vY = R ∩ (interior (K ∪ P.wR))ᶜ :=
    (P.qLP hR he bjI hKR rfl cQ bbm).2.1.symm
  obtain ⟨_,_,hout⟩ := P.mDi
    (sB owner) F hF hFi hFK htop a0V ((ayR owner).mpr rfl)
    (hk b).1 (hk b).2.1 (hk b).2.2.2.2 b (hk b).2.2.2.1 R
    (hKR.trans interior_subset)
  rw [←aoW] at hout
  refine ⟨owner,!b,k,q,t,U,W,σ,ayR,?_,hkdis,hcover,ht,hσ,aBp,hUc,
    mDh W σ hσ aBp he.compatible he.cover,hUsub,
    (fun x hx => cW.symm.subset (Or.inr hx)),f5D,?_⟩
  · intro a
    refine ⟨(hk a).1,(hk a).2.1,(hk a).2.2.1,(hk a).2.2.2.1,?_⟩
    have eBp : (sB owner).map '' k a ⊆ K := by
      rintro x ⟨z,hz,rfl⟩
      have hzB : (sB owner).map z ∈ B owner := by
        rw [(sB owner).map_eq ⟨z,(hk a).2.1 hz⟩]
        exact ((sB owner).parametrization ⟨z,(hk a).2.1 hz⟩).property
      apply hK.closed.frontier_subset
      rw [aHS]
      cases owner
      · exact Or.inl hzB
      · exact Or.inr hzB
    calc
      ((sB owner).map '' k a) ∩ P.wR =
          ((sB owner).map '' k a) ∩ (P.wR ∩ K) := by
        ext x
        exact ⟨fun hx => ⟨hx.1,hx.2,eBp hx.1⟩,fun hx => ⟨hx.1,hx.2.1⟩⟩
      _ = (sB owner).map '' q a := by rw [a0V]; exact (hk a).2.2.2.2
  · intro x hx
    change x ∈ R ∩ (interior U)ᶜ at hx
    rw [hout] at hx ⊢
    exact hnew x hx
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ×ℝ)×ℝ)
local notation "P2" => (ℝ×ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.aaEF
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qa X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (he : j3 e R)
    (hcover : ∀x∈S,∃i,x∈(e i).source)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D2×ˢIoo (-1:ℝ) 1))))
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite)
    {p : P2→X} (hp : e5 e p K.space) (hpi : InjOn p K.space)
    (hps : p '' K.space=S∩R)
    (mD : ∀x∈S∩frontier R,∃Q:Qa X V3,
      x∈Q.source ∧ Q x=0 ∧
      (∀i,(e i).symm.trans Q∈jz V3) ∧
      (∀y∈Q.source,y∈S ↔ Q y 1=0) ∧
      ∀y∈Q.source,y∈frontier R ↔ Q y 0=0) :
    ∃t:I,(t:ℝ)∈Ioo (-(1/2):ℝ) (1/2) ∧
      (∀y∈S∩frontier R,y∈P.slice t '' D2 →
        ∃C:aes e (S∩R) (P.slice t '' D2) y true,
          (∀v∈C.coordinates.source,C.chart.symm v∈R ↔ 0≤(C.coordinates v).1.2) ∧
          ∀v∈C.coordinates.source,C.chart.symm v∈frontier R ↔ (C.coordinates v).1.2=0) ∧
      (∀y∈S∩interior R,y∈P.slice t '' D2 →
        Nonempty (aes e (S∩R) (P.slice t '' D2) y false)) ∧
      Nonempty (aIt K.space D2 p (P.slice t) Q2) := by
  classical
  obtain ⟨Wi,hWi,hinterior⟩ := P.aaIr
    s he.compatible hcover hopen
  obtain ⟨Wb,hWb,fq⟩ := P.aaD9
    s he hopen mD
  obtain ⟨t,ht,htW⟩ := (Ioo_infinite (by norm_num : (-(1/2):ℝ)<1/2)).exists_notMem_finite
    (hWi.union hWb)
  have htI : t∈I := by constructor <;> linarith [ht.1,ht.2]
  have dMf : t∈Icc (-(1/2):ℝ) (1/2) := Ioo_subset_Icc_self ht
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := arl (ι:=Fin 2)
  have hPL : e5 e (P.slice t) L.space := hLs.symm ▸ P.gSy htI
  have hLi : InjOn (P.slice t) L.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val ((P.ke2 htI).injective
      (a₁:=⟨x,hLs.subset hx⟩) (a₂:=⟨y,hLs.subset hy⟩) hxy)
  have hbc : ∀y∈L.space∩Q2,P.slice t y∈p '' K.space →
      Nonempty (aes e (p '' K.space) (P.slice t '' L.space)
        (P.slice t y) true) := by
    intro y hy hyP
    have hyD := hLs.subset hy.1
    have hyS := (hps.subset hyP).1
    have auv := (P.ke3 htI ⟨y,hyD⟩).mpr hy.2
    obtain ⟨C,_,_⟩ := fq t dMf (fun h => htW (Or.inr h))
      (P.slice t y) ⟨hyS,auv⟩ ⟨y,hyD,rfl⟩
    simpa only [hps,hLs] using (show Nonempty (aes e (S∩R)
      (P.slice t '' D2) (P.slice t y) true) from ⟨C⟩)
  have hic : ∀y∈L.space\Q2,P.slice t y∈p '' K.space →
      Nonempty (aes e (p '' K.space) (P.slice t '' L.space)
        (P.slice t y) false) := by
    intro y hy hyP
    have hyD := hLs.subset hy.1
    have hyS := (hps.subset hyP).1
    have hyR := P.ke4 htI hyD
    have aB5 : P.slice t y∈interior R :=
      (mem_interior_iff_notMem_frontier hyR).mpr
        (fun h => hy.2 ((P.ke3 htI ⟨y,hyD⟩).mp h))
    have hh := hinterior t dMf (fun h => htW (Or.inl h))
      (P.slice t y) ⟨hyS,aB5⟩ ⟨y,hyD,rfl⟩
    simpa only [hps,hLs] using hh
  have hh := iOv he.compatible K L hK hL
    hp hPL hpi hLi Q2 hbc hic
  exact ⟨⟨t,htI⟩,ht,fq t dMf (fun h => htW (Or.inr h)),
    hinterior t dMf (fun h => htW (Or.inl h)),by simpa only [hLs] using hh⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaEw :
    ∃ H : C3 ≃ₜ C3, H.toOpenPartialHomeomorph ∈ jz C3 ∧
      H 0 = 0 ∧ (∀ z,(H z).2 = z.2) ∧
      (∀ z,(H z).1.1 = max z.1.1 (-z.1.2)) ∧
      (∀ z,(H z).1.2 = z.1.2+z.1.1) ∧
      ∀ z,(H z).1.1 = 0 ↔
        (z.1.1 = 0 ∧ 0 ≤ z.1.2) ∨ (z.1.2 = 0 ∧ z.1.1 ≤ 0) := by
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b := -(ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  obtain ⟨h,hh,ha,hb,hfix,_,hzero⟩ := a.qSk b
    ((1,0) : P2) ((0,-1) : P2) (by norm_num [a]) (by norm_num [b])
      (by norm_num [a]) (by norm_num [b])
  let H := h.prodCongr (Homeomorph.refl ℝ)
  have hPL (f : P2 → P2) (hf : k7 f univ) :
      k7 (fun z : C3 => (f z.1,z.2)) univ := by
    have hfst := adV
      (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap isOpen_univ
    have hsnd := adV
      (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap isOpen_univ
    have hcomp : k7 (fun z : C3 => f z.1) univ := by
      simpa [Function.comp_def] using hf.comp hfst
    exact hcomp.prod_mk hsnd
  refine ⟨H,⟨hPL h hh.1,hPL h.symm hh.2⟩,?_,fun _ => rfl,fun z => ha z.1,?_,?_⟩
  · exact Prod.ext (hfix 0 rfl (by simp [b])) rfl
  · intro z
    have ht := hb z.1
    change -(h z.1).2 = -z.1.2-z.1.1 at ht
    change (h z.1).2 = z.1.2+z.1.1
    linarith
  · intro z
    simpa [a,b,H] using hzero z.1
theorem aaEx
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (Q : Qa X V3)
    (hQ : ∀ i,(e i).symm.trans Q ∈ jz V3)
    (A : V3 ≃L[ℝ] C3) {S F : Set X} {x : X}
    (hx : x ∈ Q.source) (hQx : Q x = 0)
    (hS : ∀ y ∈ Q.source,y ∈ S ↔
      ((A (Q y)).1.1 = 0 ∧ 0 ≤ (A (Q y)).1.2) ∨
      ((A (Q y)).1.2 = 0 ∧ (A (Q y)).1.1 ≤ 0))
    (hF : ∀ y ∈ Q.source,y ∈ F ↔ (A (Q y)).2 = 0) :
    ∃ P : Qa X V3,
      P.source = Q.source ∧ x ∈ P.source ∧ P x = 0 ∧
      (∀ i,(e i).symm.trans P ∈ jz V3) ∧
      (∀ y ∈ P.source,(A (P y)).2 = (A (Q y)).2) ∧
      (∀ y ∈ P.source,y ∈ S ↔ (A (P y)).1.1 = 0) ∧
      ∀ y ∈ P.source,y ∈ F ↔ (A (P y)).2 = 0 := by
  obtain ⟨H,hH,hH0,apq,_,_,aij⟩ := aaEw
  let N := A.toHomeomorph.trans (H.trans A.symm.toHomeomorph)
  have hA := adV A.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ
  have hAi := adV A.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ
  have hN : N.toOpenPartialHomeomorph ∈ jz V3 := by
    have hHf : k7 H univ := hH.1
    have hHi : k7 H.symm univ := hH.2
    constructor
    · change k7 (fun z => A.symm (H (A z))) univ
      simpa [Function.comp_def] using hAi.comp (hHf.comp hA)
    · change k7 (fun z => A.symm (H.symm (A z))) univ
      simpa [Function.comp_def] using hAi.comp (hHi.comp hA)
  let P := Q.trans N.toOpenPartialHomeomorph
  have hPs : P.source = Q.source := by
    change Q.source ∩ Q ⁻¹' univ = Q.source
    rw [preimage_univ,inter_univ]
  have jU (y : X) : A (P y) = H (A (Q y)) := A.apply_symm_apply _
  refine ⟨P,hPs,hPs.symm.subset hx,?_,?_,?_,?_,?_⟩
  · change A.symm (H (A (Q x))) = 0
    rw [hQx,map_zero,hH0,map_zero]
  · intro i
    simpa only [P,←OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (hQ i) hN
  · intro y _
    rw [jU,apq]
  · intro y hy
    rw [jU,aij]
    exact hS y (hPs.subset hy)
  · intro y hy
    rw [jU,apq]
    exact hF y (hPs.subset hy)
theorem oG.aaDM
    {X V ι : Type*} [Qb X] [T2Space X]
    [Qc V] [Qf ℝ V] [FiniteDimensional ℝ V]
    {e : ι → Qa X V3} {S Q T F : Set X}
    (s : oG e S) (u : adW e Q T)
    (he : ∀ i j,(e i).symm.trans (e j) ∈ jz V3)
    {d q : Set V} (hd : c8 P2 d q)
    (p : V → X) (hp : e5 e p d) (hpi : InjOn p d)
    (kS : Q ∩ S = p '' d) (hdT : p '' d ⊆ T)
    (bYQ : (S \ p '' d).Nonempty) (bpp : (T \ p '' d).Nonempty)
    (H : Qa X V3)
    (hH : ∀ i,(e i).symm.trans H ∈ jz V3)
    (A : V3 ≃L[ℝ] C3) {x : X} (hx : x ∈ H.source) (hHx : H x = 0)
    (hS : ∀ y ∈ H.source,y ∈ S ↔ (A (H y)).1.1 = 0)
    (hQ : ∀ y ∈ H.source,y ∈ Q ↔ (A (H y)).1.1 ≤ 0 ∧ (A (H y)).1.2 ≤ 0)
    (hF : ∀ y ∈ H.source,y ∈ F ↔ (A (H y)).2 = 0) :
    ∃ P : Qa X V3,
      P.source = H.source ∧ x ∈ P.source ∧ P x = 0 ∧
      (∀ i,(e i).symm.trans P ∈ jz V3) ∧
      (∀ y ∈ P.source,y ∈ (S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q)) ↔ P y 1 = 0) ∧
      ∀ y ∈ P.source,y ∈ F ↔ P y 0 = 0 := by
  let HA := H.trans A.toHomeomorph.toOpenPartialHomeomorph
  have f62 : HA.source = H.source := by
    change H.source ∩ H ⁻¹' univ = H.source
    rw [preimage_univ,inter_univ]
  have oq := aaEy HA
    (fun y hy => hS y (f62.subset hy)) (fun y hy => hQ y (f62.subset hy))
  have hclosure := s.aaEz u he hd p hp hpi kS hdT bYQ bpp
  conv at hclosure => rhs; rw [←u.frontier_eq]
  obtain ⟨P,hPs,hxP,hPx,hPe,_,hPS,hPF⟩ := aaEx e H hH A
    (S := (S \ (p '' d \ p '' q)) ∪ (T \ (p '' d \ p '' q))) hx hHx
    (fun y hy => by rw [hclosure]; exact oq y (f62.symm.subset hy)) hF
  let L : C3 ≃ₗ[ℝ] V3 := {
    toFun := fun z => ![z.2,z.1.1,z.1.2]
    invFun := fun z => ((z 1,z 2),z 0)
    map_add' := by intros; ext i; fin_cases i <;> rfl
    map_smul' := by intros; ext i; fin_cases i <;> rfl
    left_inv := by intro z; rfl
    right_inv := by intro z; ext i; fin_cases i <;> rfl }
  let M := A.trans L.toContinuousLinearEquiv
  let P' := P.trans M.toHomeomorph.toOpenPartialHomeomorph
  have kep : P'.source = P.source := by
    change P.source ∩ P ⁻¹' univ = P.source
    rw [preimage_univ,inter_univ]
  have hM : M.toHomeomorph.toOpenPartialHomeomorph ∈ jz V3 :=
    ⟨adV M.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ,
      adV M.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ⟩
  refine ⟨P',kep.trans hPs,kep.symm.subset hxP,?_,?_,?_,?_⟩
  · change M (P x) = 0
    rw [hPx,map_zero]
  · intro i
    simpa only [P',←OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans (hPe i) hM
  · intro y hy
    exact hPS y (kep.subset hy)
  · intro y hy
    exact hPF y (kep.subset hy)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Rect" => J ×ˢ I
local notation "Ends" => Set.prod ({0,1} : Set ℝ) (Icc (-1 : ℝ) 1)
local notation "Sides" => Set.prod (Icc (0 : ℝ) 1) ({-1,1} : Set ℝ)
local notation "Corners" => Set.prod ({0,1} : Set ℝ) ({-1,1} : Set ℝ)
local notation "RectRim" => Ends ∪ Sides
local notation "Wide" => Set.prod (Icc (-1 : ℝ) 2) (Icc (-1 : ℝ) 1)
local notation "WideRim" => Set.union (Set.prod ({-1,2} : Set ℝ) (Icc (-1 : ℝ) 1))
  (Set.prod (Icc (-1 : ℝ) 2) ({-1,1} : Set ℝ))
theorem aaEG
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R E F S B T : Set X}
    (he : j3 e R) (hR : Qe R)
    (u : adW e B T) (hBE : B ⊆ E) (hBR : B ⊆ interior R)
    (hFE : F ⊆ E)
    {a r : P2 → X} {k : P2 × ℝ → X}
    (ha : e5 e a Rect) (hai : InjOn a Rect)
    (hr : e5 e r Rect) (hri : InjOn r Rect)
    (hk : e5 e k (Rect ×ˢ J)) (hki : InjOn k (Rect ×ˢ J))
    (hk0 : ∀ z ∈ Rect,k (z,0) = r z)
    (har : EqOn a r Ends)
    (hkE : ∀ z ∈ Rect ×ˢ J,k z ∈ E ↔ z.2 = 0)
    (hkS : ∀ z ∈ Rect ×ˢ J,k z ∈ S ↔ z.1.1 = 0 ∨ z.1.1 = 1)
    (hkR : k '' (Rect ×ˢ J) ⊆ interior R)
    (hBS : B ∩ S = a '' Rect) (haT : a '' Rect ⊆ T)
    (haF : ∀ z ∈ Rect,a z ∈ F ↔ z.1 = 0 ∨ z.1 = 1)
    (hrT : r '' Rect ⊆ T) (hTF : T ∩ F = r '' Rect)
    (bpp : (T \ r '' Rect).Nonempty)
    (v : adW e (k '' (Rect ×ˢ J))
      (k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ))))) :
    c8 P2 Wide WideRim ∧
    ∃ (Q T' : Set X) (f : P2 → X),
      Nonempty (adW e Q T') ∧ Q = B ∪ k '' (Rect ×ˢ J) ∧ Q ⊆ interior R ∧
      e5 e f Wide ∧ InjOn f Wide ∧
      Q ∩ S = f '' Wide ∧ f '' Wide ⊆ T' ∧
      f '' Wide ∩ F = r '' Ends ∧ f '' WideRim ∩ F = r '' Corners ∧
      T' ∩ F = r '' RectRim ∧ (T' \ f '' Wide).Nonempty ∧
      (T' \ (f '' Wide \ f '' WideRim)) ∩ F = r '' Sides := by
  have afm : c8 P2 Rect RectRim :=
    (aa2 (by norm_num : (0 : ℝ) < 1)).prod
      (aa2 (by norm_num : (-1 : ℝ) < 1))
  have rP : Ends ⊆ Rect := fun z hz => afm.1 (Or.inl hz)
  have aCa : Corners ⊆ Ends := by
    intro z hz
    refine ⟨hz.1,?_⟩
    rcases hz.2 with h | h
    · rw [h]; norm_num
    · rw [mem_singleton_iff.mp h]; norm_num
  have hrF : r '' Rect ⊆ F := hTF.symm.subset.trans inter_subset_right
  have hrB : r '' Rect ⊆ B := hrT.trans u.aoY
  have haE : a '' Rect ⊆ E := haT.trans (u.aoY.trans hBE)
  have hkF (z : P2 × ℝ) (hz : z ∈ Rect ×ˢ J) : k z ∈ F ↔ z.2 = 0 := by
    constructor
    · exact fun h => (hkE z hz).mp (hFE h)
    · intro ht
      rw [show z = (z.1,0) from Prod.ext rfl ht,hk0 z.1 hz.1]
      exact hrF ⟨z.1,hz.1,rfl⟩
  have btG (z : P2) (hz : z ∈ Rect) : r z ∈ S ↔ z.1 = 0 ∨ z.1 = 1 := by
    rw [←hk0 z hz]
    exact hkS (z,0) ⟨hz,by norm_num⟩
  have b5G : B ∩ k '' (Rect ×ˢ J) = r '' Rect := by
    apply Subset.antisymm
    · rintro x ⟨hxB,z,hz,rfl⟩
      have ht := (hkE z hz).mp (hBE hxB)
      exact ⟨z.1,hz.1,by rw [show z = (z.1,0) from Prod.ext rfl ht,hk0 z.1 hz.1]⟩
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨hrB ⟨z,hz,rfl⟩,(hk0 z hz) ▸ ⟨(z,0),⟨hz,by norm_num⟩,rfl⟩⟩
  have qSm : r '' Rect ⊆ k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ))) := by
    rintro x ⟨z,hz,rfl⟩
    exact ⟨(z,0),Or.inr ⟨hz,Or.inl rfl⟩,hk0 z hz⟩
  have aaEH : (k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ))) \ r '' Rect).Nonempty := by
    refine ⟨k ((0,0),1),⟨((0,0),1),Or.inr ⟨by norm_num,by simp⟩,rfl⟩,?_⟩
    intro h
    have ht := (hkE ((0,0),1) (by norm_num)).mp (hFE (hrF h))
    norm_num at ht
  obtain ⟨joined⟩ := u.kej he hR v
    (hBR.trans interior_subset) (hkR.trans interior_subset) afm r hr hri hrT qSm bpp aaEH b5G
  let Q := B ∪ k '' (Rect ×ˢ J)
  let T' := (T \ (r '' Rect \ r '' RectRim)) ∪
    ((k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ)))) \ (r '' Rect \ r '' RectRim))
  have bqY : (k '' (Rect ×ˢ J)) ∩ S = k '' (Ends ×ˢ J) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hx⟩
      have h := (hkS z hz).mp hx
      exact ⟨z,⟨⟨h.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mpr h)),hz.1.2⟩,hz.2⟩,rfl⟩
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨⟨z,⟨rP hz.1,hz.2⟩,rfl⟩,(hkS z ⟨rP hz.1,hz.2⟩).mpr
        (hz.1.1.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mp h)))⟩
  obtain ⟨hd,f,hf,hfi,hfa,aNM,dMJ,hfF,mI5⟩ := aaDW
    he.compatible ha hai hk hki (fun t ht => (hk0 (0,t) ⟨by norm_num,ht⟩).trans
      (har ⟨by simp,ht⟩).symm) (fun t ht => (hk0 (1,t) ⟨by norm_num,ht⟩).trans
      (har ⟨by simp,ht⟩).symm) haE (fun z hz h => (hkE z hz).mp h) haF hkF
  have hQS : Q ∩ S = f '' Wide := by
    rw [show Q = B ∪ k '' (Rect ×ˢ J) from rfl,union_inter_distrib_right,hBS,bqY,aNM]
    rfl
  have ftJ (x : X) (hx : x ∈ r '' Rect) (hxS : x ∈ S) : x ∈ r '' RectRim := by
    rcases hx with ⟨z,hz,rfl⟩
    have h := (btG z hz).mp hxS
    exact ⟨z,Or.inl ⟨h.elim Or.inl (fun h => Or.inr (mem_singleton_iff.mpr h)),hz.2⟩,rfl⟩
  have hfT : f '' Wide ⊆ T' := by
    rw [aNM]
    rintro x (hx | hx)
    · exact Or.inl ⟨haT hx,fun h => h.2 (ftJ x h.1 (hBS.symm.subset hx).2)⟩
    · rcases hx with ⟨z,hz,rfl⟩
      have hzS := (bqY.symm.subset ⟨z,hz,rfl⟩).2
      exact Or.inr ⟨⟨z,Or.inl ⟨Or.inl hz.1,hz.2⟩,rfl⟩,
        fun h => h.2 (ftJ _ h.1 hzS)⟩
  have cLz : (k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ)))) ∩ F = r '' Rect := by
    apply Subset.antisymm
    · rintro x ⟨hx,hxF⟩
      obtain ⟨z,hz,rfl⟩ := v.aoY hx
      have ht := (hkF z hz).mp hxF
      exact ⟨z.1,hz.1,by rw [show z = (z.1,0) from Prod.ext rfl ht,hk0 z.1 hz.1]⟩
    · exact fun x hx => ⟨qSm hx,hrF hx⟩
  have mI6 : T' ∩ F = r '' RectRim := by
    apply Subset.antisymm
    · rintro x ⟨hx,hxF⟩
      rcases hx with hx | hx
      · by_contra hn; exact hx.2 ⟨hTF.subset ⟨hx.1,hxF⟩,hn⟩
      · by_contra hn; exact hx.2 ⟨cLz.subset ⟨hx.1,hxF⟩,hn⟩
    · intro x hx
      have hxd := (image_mono afm.1) hx
      exact ⟨Or.inl ⟨hrT hxd,fun h => h.2 hx⟩,hrF hxd⟩
  have qSn : f '' Wide ∩ F = r '' Ends := hfF.trans (har.image_eq)
  have qSo : f '' WideRim ∩ F = r '' Corners := mI5.trans ((har.mono aCa).image_eq)
  have aaEI : (T' \ f '' Wide).Nonempty := by
    have hz : ((1/2,1) : P2) ∈ RectRim := Or.inr ⟨by norm_num,by simp⟩
    have hx := mI6.symm.subset ⟨(1/2,1),hz,rfl⟩
    refine ⟨r (1/2,1),hx.1,?_⟩
    intro h
    have hxS := (hQS.symm.subset h).2
    have hbad := (btG (1/2,1) (afm.1 hz)).mp hxS
    norm_num at hbad
  refine ⟨hd,Q,T',f,⟨joined⟩,rfl,union_subset hBR hkR,hf,hfi,hQS,hfT,qSn,qSo,mI6,aaEI,?_⟩
  have himg : r '' Sides = (r '' RectRim \ r '' Ends) ∪ r '' Corners := by
    have hs : Sides = (RectRim \ Ends) ∪ Corners := by
      ext z
      simp only [mem_union,mem_sdiff]
      constructor
      · intro h
        by_cases hz : z.1=0 ∨ z.1=1
        · exact Or.inr ⟨hz,h.2⟩
        · exact Or.inl ⟨Or.inr h,fun hh => hz hh.1⟩
      · rintro (⟨h,hn⟩ | h)
        · rcases h with h | h
          · exact False.elim (hn h)
          · exact h
        · exact ⟨by rcases h.1 with h' | h' <;> rw [h'] <;> norm_num,h.2⟩
    conv_lhs => rw [hs]
    rw [image_union,(hri.mono afm.1).image_sdiff_subset (fun z hz => Or.inl hz)]
  rw [himg]
  ext x
  have h0 := Set.ext_iff.mp mI6 x
  have h1 := Set.ext_iff.mp qSn x
  have h2 := Set.ext_iff.mp qSo x
  have hc : x ∈ r '' Corners → x ∈ r '' RectRim :=
    fun h => (image_mono (aCa.trans (fun z hz => Or.inl hz))) h
  have hcf : x ∈ r '' Corners → x ∈ F :=
    fun h => hrF ((image_mono (aCa.trans rP)) h)
  simp only [mem_inter_iff,mem_sdiff,mem_union] at *
  tauto
theorem oG.aaEJ
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R E F S B T : Set X}
    (s : oG e S) (he : j3 e R) (hR : Qe R)
    (u : adW e B T) (hBE : B ⊆ E) (hBR : B ⊆ interior R)
    (hFE : F ⊆ E) (hSR : S ⊆ interior R)
    {a r : P2 → X} {k : P2 × ℝ → X}
    (ha : e5 e a Rect) (hai : InjOn a Rect)
    (hr : e5 e r Rect) (hri : InjOn r Rect)
    (hk : e5 e k (Rect ×ˢ J)) (hki : InjOn k (Rect ×ˢ J))
    (hk0 : ∀ z ∈ Rect,k (z,0) = r z) (har : EqOn a r Ends)
    (hkE : ∀ z ∈ Rect ×ˢ J,k z ∈ E ↔ z.2 = 0)
    (hkS : ∀ z ∈ Rect ×ˢ J,k z ∈ S ↔ z.1.1 = 0 ∨ z.1.1 = 1)
    (hkR : k '' (Rect ×ˢ J) ⊆ interior R)
    (hBS : B ∩ S = a '' Rect) (haT : a '' Rect ⊆ T)
    (haF : ∀ z ∈ Rect,a z ∈ F ↔ z.1 = 0 ∨ z.1 = 1)
    (hrT : r '' Rect ⊆ T) (hTF : T ∩ F = r '' Rect)
    (bpp : (T \ r '' Rect).Nonempty)
    (v : adW e (k '' (Rect ×ˢ J))
      (k '' ((RectRim ×ˢ J) ∪ (Rect ×ˢ ({0,1} : Set ℝ)))))
    (gR2 : ¬∃ H, H ⊆ R ∧ Nonempty (adW e H S)) :
    ∃ (Q T' S' : Set X) (f : P2 → X) (g : V3 → X) (d q : Set V3),
      Nonempty (adW e Q T') ∧ Q = B ∪ k '' (Rect ×ˢ J) ∧ Q ⊆ interior R ∧
      c8 P2 Wide WideRim ∧ e5 e f Wide ∧ InjOn f Wide ∧
      Q ∩ S = f '' Wide ∧ f '' Wide ⊆ T' ∧
      c8 P2 d q ∧ e5 e g d ∧ InjOn g d ∧
      g '' d = T' \ (f '' Wide \ f '' WideRim) ∧ g '' q = f '' WideRim ∧
      S' = (S \ (f '' Wide \ f '' WideRim)) ∪ g '' d ∧
      Nonempty (oG e S') ∧ S' ⊆ interior R ∧
      (¬∃ H, H ⊆ R ∧ Nonempty (adW e H S')) ∧
      Q ∩ S' = g '' d ∧ g '' d ∩ F = r '' Sides ∧
      S' ∩ F = ((S ∩ F) \ (r '' Ends \ r '' Corners)) ∪ r '' Sides := by
  obtain ⟨hd,Q,T',f,⟨joined⟩,hQ,hQR,hf,hfi,hQS,hfT,hfF,mI5,hTF',gR8,kH⟩ :=
    aaEG he hR u hBE hBR hFE ha hai hr hri hk hki hk0 har
      hkE hkS hkR hBS haT haF hrT hTF bpp v
  have bYQ : (S \ f '' Wide).Nonempty := by
    by_contra hn
    have hSQ : S ⊆ Q := by
      intro x hx
      have hxA : x ∈ f '' Wide := by
        by_contra hxA
        exact hn ⟨x,hx,hxA⟩
      exact (hQS.symm.subset hxA).1
    obtain ⟨H,hHQ,hH⟩ := s.qSp he.compatible joined hSQ
    exact gR2 ⟨H,hHQ.trans (hQR.trans interior_subset),hH⟩
  obtain ⟨_,g,_,_,d,q,_,hgd,_,hg,_,hgi,_,ax9,_,dtx,hnew,gR9⟩ :=
    s.qSq joined he.compatible hd f hf hfi hQS hfT bYQ gR8
  obtain ⟨_,_,hnon⟩ := s.aaEK he hR joined hQR hSR
    hd f hf hfi hQS hfT bYQ gR8 gR2
  let S' := (S \ (f '' Wide \ f '' WideRim)) ∪ (T' \ (f '' Wide \ f '' WideRim))
  refine ⟨Q,T',S',f,g,d,q,⟨joined⟩,hQ,hQR,hd,hf,hfi,hQS,hfT,hgd,hg,hgi,ax9,dtx,
    ?_,hnew,union_subset (sdiff_subset.trans hSR)
      (sdiff_subset.trans (joined.aoY.trans hQR)),hnon,?_,?_,?_⟩
  · rw [ax9]
  · rw [ax9]; exact gR9
  · rw [ax9]; exact kH
  · have hret : (S \ (f '' Wide \ f '' WideRim)) ∩ F =
        (S ∩ F) \ (r '' Ends \ r '' Corners) := by
      ext x
      have h0 := Set.ext_iff.mp hfF x
      have h1 := Set.ext_iff.mp mI5 x
      simp only [mem_inter_iff,mem_sdiff] at *
      tauto
    exact (union_inter_distrib_right _ _ _).trans (congrArg₂ (· ∪ ·) hret kH)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "CY" => sphere (0 : Fin 2 → ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem aiV.aaFO
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → OpenPartialHomeomorph (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 1)
    (p : P2 → lY ι κ L)
    (hp : ContinuousOn p Ann) (hpi : InjOn p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior (p7 ι κ L) ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆
      interior (p7 ι κ L))
    (rP : ∀ z : Ann, p z ∈ frontier (p7 ι κ L) ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1)
    {n : ℕ} (P : Polygon P2 (n+3)) (hP : P.vH)
    (hPi : Function.Injective P)
    (ahb : ∀ x ∈ P.boundary ℝ, -1 < depth 8 x ∧ depth 8 x < 1)
        (beB : dO.aeD 8 1 ⊆ P.inside)
    {S : Set (lY ι κ L)} (s : oG e S)
    {A U C : Set P2} {f : P2 → lY ι κ L}
    {u0 u1 c d : P2} (hA : c8 P2 A (U ∪ C))
    (hU : c8 ℝ U {u0,u1}) (hC : c8 ℝ C {u0,u1})
    (hUC : U ∩ C = {u0,u1}) (hu : u0 ≠ u1)
    (hf : ContinuousOn f A) (hfi : InjOn f A)
    (hS : f '' A ∩ S = f '' C)
    (hF : f '' A ∩ frontier (closure (p7 ι κ L \ D)) = f '' U)
    (hPS : p '' P.boundary ℝ ⊆ S)
    (hc : c ∈ P.boundary ℝ) (hd : d ∈ P.boundary ℝ) (hcd : c ≠ d)
    (h0 : f u0 = p c) (h1 : f u1 = p d)
    (hinter : f '' U ∩ p '' P.boundary ℝ = {f u0,f u1}) :
    let E := closure (p7 ι κ L \ D)
    ∃ V W : Set P2, c8 ℝ V {c,d} ∧ c8 ℝ W {c,d} ∧
      V ∪ W = P.boundary ℝ ∧ V ∩ W = {c,d} ∧
      ∃ O : Set (frontier E), IsOpen O ∧ IsCompact (closure O) ∧ IsSimplyConnected O ∧
        closure O ≠ univ ∧
        ((Subtype.val : frontier E → lY ι κ L) '' frontier O =
            f '' U ∪ p '' V ∨
         (Subtype.val : frontier E → lY ι κ L) '' frontier O =
            f '' U ∪ p '' W) ∧
        Disjoint (Subtype.val '' O) (p '' P.boundary ℝ) ∧
        ∀ j : C(closedBall (0 : Fin 2 → ℝ) 1,frontier E),
          Function.Injective j → range j ⊆ closure O →
          ∀ (m : ℕ) (Q : Polygon P2 (m+3)), Q.vH →
            Function.Injective Q →
            (∀ x ∈ Q.boundary ℝ,-1 < depth 8 x ∧ depth 8 x < 1) →
            dO.aeD 8 1 ⊆ Q.inside →
            ¬p '' Q.boundary ℝ ⊆ Subtype.val '' range j := by
  classical
  intro E
  let X := lY ι κ L
  let R := p7 ι κ L
  have hUA : U ⊆ A := subset_union_left.trans hA.1
  have hCA : C ⊆ A := subset_union_right.trans hA.1
  have dX6 : c8 ℝ U (U ∩ C) := hUC.symm ▸ hU
  obtain ⟨Wc,hWe,qS0,a,ha,hal,side,z4⟩ :=
    b.aaGF he hdim hi p hp hpi cW kL hint rP
      P hP hPi ahb beB hPS hA dX6 hf hfi hS hF
  let B := (fun z => (Wc z : X)) ''
    {z : CY × J | if side then 0 ≤ (z.2 : ℝ) else (z.2 : ℝ) ≤ 0}
  let Old := {x : X | x ∈ E ∩ frontier R ∧ x.1 = a side}
  let End := Old ∪ B
  change IsCompact End ∧ _ at z4
  obtain ⟨aFL,hUE,hPE,F,hFi,hFO,dgv,H,bk8,afyr,v,hvi,hvn,hFB,dbD⟩ := z4
  have f69 : P.boundary ℝ ⊆ Ann := fun z hz =>
    arO.mpr ⟨(ahb z hz).1.le,(ahb z hz).2.le⟩
  let q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup) := ⟨Prod.snd,continuous_snd⟩
  obtain ⟨V,W,hV,hW,hVW,e1d,O,ho,hko,f6Z,fft,qS2⟩ :=
    s.aaGG L (by omega)
      hA hf hfi hCA hC.isConnected hS q aFL F hFi dgv dbD H subset_union_right
      v hvn hFB hU hu hUA hUE P hP hPi hc hd hcd (hp.mono f69) (hpi.mono f69)
      h0 h1 hinter hPS bk8
  have hcover : (E ∩ frontier R) ∪ (E ∩ D) = frontier E := by
    obtain ⟨_,_,_,kS,_,_,hfr⟩ := b.bQQ he hdim hi
    rw [hfr,←kS]
    exact union_comm _ _
  have qS3 : End ⊆ frontier E := by
    rintro x (hx | ⟨z,_,rfl⟩)
    · exact hcover.subset (Or.inl hx.1)
    · exact hcover.subset (Or.inr (Wc z).property)
  let inc : End → frontier E := fun x => ⟨x,qS3 x.property⟩
  let : CompactSpace End := isCompact_iff_compactSpace.mp aFL
  have hic : Continuous inc := continuous_subtype_val.subtype_mk _
  have hii : Function.Injective inc := fun x y hh =>
    Subtype.ext (congrArg (fun z : frontier E => (z : X)) hh)
  have aaGH := hic.isClosedEmbedding hii
  have hrange : range inc = (Subtype.val ⁻¹' End : Set (frontier E)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩; exact z.property
    · intro hx; exact ⟨⟨x,hx⟩,Subtype.ext rfl⟩
  have htop := b.aaDB he hdim hi Wc hWe a ha hal side
  have aaGI : inc '' O ⊆ interior (range inc) := by
    rw [hrange,htop.1]
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨z.property,?_⟩
    intro loK
    exact disjoint_left.mp qS2 (mem_image_of_mem Subtype.val hz) (qS0.subset loK)
  obtain ⟨ho',e1p,aaGJ,iud,arA⟩ :=
    aaEB aaGH ho hko f6Z aaGI
  have kZ : closure (inc '' O) ≠ univ := by
    intro hall
    have hsub : closure (inc '' O) ⊆ range inc := by
      rw [iud]
      exact image_subset_range _ _
    have aaGK : range inc = univ := eq_univ_of_subset hsub hall
    have aaGL : frontier (Subtype.val ⁻¹' End : Set (frontier E)) = ∅ := by
      rw [←hrange,aaGK,frontier_univ]
    have aaGM := htop.2.1.symm.trans aaGL
    obtain ⟨y,hy⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one :
      (sphere (0 : Fin 2 → ℝ) 1).Nonempty)
    let z : CY := ⟨y,hy⟩
    have hzE : (H (z,1) : X) ∈ End := Or.inr (H (z,1)).property
    have hzC := qS0.symm.subset (bk8.subset (mem_range_self z))
    exact (aaGM.subset
      (show (⟨H (z,1),qS3 hzE⟩ : frontier E) ∈ Subtype.val ⁻¹'
        ((fun z => (Wc z : X)) '' {z | (z.2 : ℝ) = 0}) from hzC))
  refine ⟨V,W,hV,hW,hVW,e1d,inc '' O,ho',e1p,aaGJ,kZ,?_,?_,?_⟩
  · rw [arA,image_image]
    exact fft
  · apply disjoint_left.mpr
    rintro x ⟨_,⟨z,hz,rfl⟩,rfl⟩ hx
    exact disjoint_left.mp qS2 (mem_image_of_mem Subtype.val hz) hx
  · intro j hji hjO m Q hQ hQi gSc mJj hQj
    have aaGN (z : closedBall (0 : Fin 2 → ℝ) 1) : (j z : X) ∈ End := by
      have hh := hjO (mem_range_self z)
      rw [iud] at hh
      obtain ⟨y,hy,hyy⟩ := hh
      exact (congrArg (fun w : frontier E => (w : X)) hyy) ▸ y.property
    let jE : C(closedBall (0 : Fin 2 → ℝ) 1,End) :=
      ⟨fun z => ⟨j z,aaGN z⟩,(continuous_subtype_val.comp j.continuous).subtype_mk _⟩
    have hjiE : Function.Injective jE := fun z w hh =>
      hji (Subtype.ext (congrArg (fun x : End => (x : X)) hh))
    have qS4 : p '' Q.boundary ℝ ⊆ (Subtype.val : End → X) '' range jE := by
      intro x hx
      obtain ⟨y,⟨z,hzy⟩,hyx⟩ := hQj hx
      exact ⟨jE z,mem_range_self z,(congrArg Subtype.val hzy).trans hyx⟩
    have hQB : p '' Q.boundary ℝ ⊆ B := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := hx
      obtain ⟨y,hy,hyp⟩ := qS4 ⟨z,hz,rfl⟩
      have ixu : p z ∈ End := hyp ▸ y.property
      rcases ixu with hold | sW
      · exact False.elim (hold.1.2.2 (hint ⟨z,gSc z hz,rfl⟩))
      · exact sW
    have hT : p '' Ann = E ∩ D :=
      (f67 p hp cW kL hint rP).trans
        (he.e1l b.ball.isCompact.isClosed b.a0c
          b.ball.aJn).symm
    have mIV : B ⊆ p '' Ann := by
      rintro _ ⟨z,hz,rfl⟩
      exact hT.symm.subset (Wc z).property
    exact aaD1 (by omega) L
      (show B ⊆ End from subset_union_right) F hFi
      (fun x => dbD.subset (mem_range_self x)) H v hvi hvn hFB
      jE hjiE p hp hpi mIV Q hQ hQi gSc mJj hQB qS4
theorem aaFT
    {X : Type*} [Qb X] {F T : Set X} {O : Set F}
    (hO : IsOpen O) (hT : IsPreconnected T) (hTF : T ⊆ F)
    (hdis : Disjoint (Subtype.val '' frontier O) T)
    (hnot : ¬ T ⊆ Subtype.val '' closure O) :
    Disjoint (Subtype.val '' closure O) T := by
  let A : Set F := Subtype.val ⁻¹' T
  have dtE : Subtype.val '' A = T := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩; exact hz
    · intro x hx; exact ⟨⟨x,hTF hx⟩,hx,rfl⟩
  have hA : IsPreconnected A := Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    (dtE.symm ▸ hT)
  have aSX : Disjoint (frontier O) A := disjoint_left.mpr (fun x hx ha =>
    disjoint_left.mp hdis (mem_image_of_mem Subtype.val hx) ha)
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hxT
  have hxn : x ∉ frontier O := fun hh =>
    disjoint_left.mp hdis (mem_image_of_mem Subtype.val hh) hxT
  have xQ : x ∈ O := by
    have hh : x ∈ closure O \ frontier O := ⟨hx,hxn⟩
    rwa [closure_sdiff_frontier,hO.interior_eq] at hh
  have hsub := hA.aTT hO aSX ⟨x,hxT,xQ⟩
  apply hnot
  intro y hy
  exact ⟨⟨y,hTF hy⟩,subset_closure (hsub hy),rfl⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "Rim" => sphere (0 : Fin 2 → ℝ) 1
local notation "I" => Icc (0 : ℝ) 1
theorem oG.aaDh
    {X α : Type*} [MetricSpace X]
    {e : α → Qa X V3} {R S E D : Set X}
    (s : oG e S) (he : j3 e R) (heE : j3 e E) (hR : Qe R)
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
    (K : SimplicialComplex ℝ P2) (hK : K.faces.Finite) {B : Set P2} (p : P2 → X)
    (hp : e5 e p K.space) (hpi : InjOn p K.space) (hps : p '' K.space = S ∩ E)
    (dH9 : ∀ z ∈ K.space, p z ∈ frontier E ↔ z ∈ B)
    {C Z q : Set P2}
    (hC : c8 ℝ C (C ∩ B)) (hCK : C ⊆ K.space)
    (g : P2 → X) (hg : e5 e g Z) (hgi : InjOn g Z)
    (hZ : c8 ℝ Z q) (hgZ : g '' Z ⊆ S ∩ frontier E)
    (hgq : g '' q = p '' (C ∩ B))
    (hinter : p '' C ∩ g '' Z = p '' (C ∩ B))
    (hno : ¬ ∃ A U : Set P2, c8 P2 A (U ∪ C) ∧
      c8 ℝ U (U ∩ C) ∧ A ⊆ K.space ∧ A ∩ B = U)
    {d r : Set P2} (hd : c8 P2 d r)
    (f k : P2 → X) (hfi : InjOn f d)
    (e1e : f '' r = p '' C ∪ g '' Z)
    (hk : e5 e k d) (hki : InjOn k d)
    (hkE : k '' d ⊆ interior E)
    (H : C(I × d,E))
    (hH0 : ∀ z : d,(H (0,z) : X)=f z)
    (hH1 : ∀ z : d,(H (1,z) : X)=k z)
    (dso : ∀ (t : I) (z : d),(H (t,z) : X) ∈ S ↔ (z : P2) ∈ r) :
    False := by
  obtain ⟨gamma,delta,kN,_,aaHz,aaHA,hhom⟩ :=
    aaHB hd hfi hki H hH0 hH1 dso
  have aRx : ∀ z ∈ d,k z ∈ S ↔ z ∈ r := by
    intro z hz
    rw [←hH1 ⟨z,hz⟩]
    exact dso 1 ⟨z,hz⟩
  have aag := s.aaE0 he heE hR hSR hn
    hE hER Q G hDQ hQ hCQ hG hGs hpres hGc hdegree mD hmin
    K hK p hp hpi hps dH9 hd k hk hki
    (fun z hz => hkE ⟨z,hz,rfl⟩) aRx delta aaHA.subset
  have mJY : gamma.Nullhomotopic := by
    obtain ⟨x,hx⟩ := aag
    exact ⟨x,hhom.trans hx⟩
  have dX1 : ∀ x ∈ S ∩ frontier E,∃ T : Qa X V3,
      x ∈ T.source ∧ T x = 0 ∧
      (∀ i,(e i).symm.trans T ∈ jz V3) ∧
      (∀ y ∈ T.source,y ∈ S ↔ T y 1 = 0) ∧
      ∀ y ∈ T.source,y ∈ frontier E ↔ T y 0 = 0 := by
    intro x hx
    obtain ⟨T,hxT,_,_,hT0,hT,_,hTS,hTE⟩ :=
      mD (Q x) (hGs.symm.subset (mem_image_of_mem Q hx)) univ isOpen_univ (mem_univ _)
    exact ftB Q hQ T hT (hCQ hx) hxT hT0 hTS hTE
  obtain ⟨A,U,hA,hU,hAK,hAB,_⟩ :=
    s.aaE8 heE hE K hK p hp hpi hps
      dH9 dX1 hC hCK g hg hgi hZ hgZ hgq hinter gamma kN
      (aaHz.trans e1e) mJY
  exact hno ⟨A,U,hA,hU,hAK,hAB⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Base" => frontier (aqr 1)
local notation "I" => Icc (0 : ℝ) 1
theorem ank.mFa
    {X E ι κ : Type*} [MetricSpace X] [Finite κ] [DecidableEq κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {f : X → E} {R U bnq : Set X}
    (O S : κ → Set X) (W : ∀ k, (S k × unitInterval) ≃ₜ closure (O k))
    (hR : IsCompact R) (he : j3 e R)
    (akn : j3 e (R \ ⋃ k, O k))
    (hO : ∀ k, IsOpen (O k)) (hOR : ∀ k, closure (O k) ⊆ interior R)
    (hdis : Pairwise fun k l => Disjoint (closure (O k)) (closure (O l)))
    (amu : ∀ k z, (W k z : X) ∈ O k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (bkS : ∀ k z, (W k z : X) ∈ S k ↔ (z.2 : ℝ) = 1/2)
    (hSC : ∀ k, S k ⊆ closure (O k)) (sS : ∀ k, oG e (S k))
    (B : κ × Bool → Set X) (sB : ∀ j, oG e (B j))
    (avM : Pairwise fun j l => Disjoint (B j) (B l))
    (hBsub : ∀ j, B j ⊆ closure (O j.1))
    (aCk : frontier (R \ ⋃ k, O k) = frontier R ∪ ⋃ j, B j)
    (i : κ) (a : X)
    (hC : IsCompact (connectedComponentIn (R \ ⋃ k : {k : κ // k ≠ i}, O k.val) a))
    (aXy : j3 e (connectedComponentIn (R \ ⋃ k : {k : κ // k ≠ i}, O k.val) a))
    (caps : oG e bnq)
    (WU : U ≃ₜ (Base ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (Base ×ˢ I))
    (aBp : ∀ z : (Base ×ˢ I : Set (P3 × ℝ)), σ z = (WU.symm z : X))
    (b : Bool) (hSU : bnq ⊆ U)
    (hUC : U ⊆ interior (connectedComponentIn (R \ ⋃ k : {k : κ // k ≠ i}, O k.val) a))
    (hmark : ∀ x : U, (x : X) ∈ bnq ↔ (WU x : P3 × ℝ).2 = if b then (1 : ℝ) else 0)
    (hno : ank e f
      ((R \ ⋃ k : {k : κ // k ≠ i}, O k.val) \ interior U))
    (mFq : ank e f
      (connectedComponentIn (R \ ⋃ k : {k : κ // k ≠ i}, O k.val) a \ interior U))
    (L : SimplicialComplex ℝ E) (g : E → X)
    (hf : ∀ j, k7 (f ∘ (e j).symm) (e j).target)
    (hg : e5 e g L.space) (hgi : InjOn g L.space)
    (hreal : ∀ x ∈ R, f x ∈ L.space ∧ g (f x) = x) :
    ∃ (Oc : Set X) (Hc : (bnq × unitInterval) ≃ₜ closure Oc),
      let O' := Function.update O i Oc
      let S' := Function.update S i bnq
      ∃ (sS' : ∀ k, oG e (S' k))
        (W' : ∀ k, (S' k × unitInterval) ≃ₜ closure (O' k))
        (G : κ × Bool → Set X) (_sG : ∀ j, oG e (G j)),
        IsOpen Oc ∧ closure Oc ⊆ interior
          (connectedComponentIn (R \ ⋃ k : {k : κ // k ≠ i}, O k.val) a) ∧
        (∀ z, (Hc z : X) ∈ Oc ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ z, (Hc z : X) ∈ bnq ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ k, IsOpen (O' k) ∧ closure (O' k) ⊆ interior R) ∧
        Pairwise (fun k l => Disjoint (closure (O' k)) (closure (O' l))) ∧
        (∀ k z, (W' k z : X) ∈ O' k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
        (∀ k z, (W' k z : X) ∈ S' k ↔ (z.2 : ℝ) = 1/2) ∧
        (∀ k, S' k ⊆ closure (O' k)) ∧
        (∀ k (hk : k ≠ i) (z : S' k × unitInterval),
          (W' k z : X) = (W k (⟨z.1,(by simpa [S',Function.update_of_ne hk] using z.1.property)⟩,z.2) : X)) ∧
        Pairwise (fun k l => Disjoint (S' k) (S' l)) ∧
        IsCompact (R \ ⋃ k, O' k) ∧ j3 e (R \ ⋃ k, O' k) ∧
        ank e f (R \ ⋃ k, O' k) ∧
        Pairwise (fun j l => Disjoint (G j) (G l)) ∧
        (∀ j, G j ⊆ closure (O' j.1)) ∧
        frontier (R \ ⋃ k, O' k) = frontier R ∪ ⋃ j, G j := by
  classical
  let A := R \ ⋃ k : {k : κ // k ≠ i}, O k.val
  let C := connectedComponentIn A a
  have hCA : C ⊆ A := connectedComponentIn_subset A a
  have hCR : C ⊆ R := hCA.trans inter_subset_left
  obtain ⟨c,ε,hc,hci,hzero,hε,au7,cQ,hopen,aatp,D,sD,H,
      j8,b25,bbj,aBz,hOf,bbm,hcl,hHO,hHS,hScl⟩ :=
    caps.aatq hC aXy WU σ hσ aBp b hSU hUC
      hmark isOpen_univ (subset_univ _) mFq L g hf hg hgi
      (fun x hx => hreal x (hCR hx))
  let Oc := c '' (sphere (0 : V3) 1 ×ˢ Ioo (-ε) ε)
  have hOc : IsOpen Oc := hopen ε hε le_rfl
  let Hc := (caps.parametrization.symm.prodCongr (Homeomorph.refl unitInterval)).trans H
  have mFr (z : bnq × unitInterval) : (Hc z : X) ∈ Oc ↔
      (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1 := hHO (caps.parametrization.symm z.1,z.2)
  have mFs (z : bnq × unitInterval) : (Hc z : X) ∈ bnq ↔
      (z.2 : ℝ) = 1/2 := hHS (caps.parametrization.symm z.1,z.2)
  let O' := Function.update O i Oc
  let S' := Function.update S i bnq
  let sS' : ∀ k, oG e (S' k) := fun k => by
    by_cases hk : k = i
    · subst k; simpa [S'] using caps
    · simpa [S',Function.update_of_ne hk] using sS k
  let W' : ∀ k, (S' k × unitInterval) ≃ₜ closure (O' k) := fun k => by
    by_cases hk : k = i
    · exact (((Homeomorph.setCongr (by simp [S',hk] : S' k = bnq)).prodCongr
        (Homeomorph.refl unitInterval)).trans Hc).trans
        (Homeomorph.setCongr (by simp [O',hk] : closure Oc = closure (O' k)))
    · exact (((Homeomorph.setCongr (by simp [S',hk] : S' k = S k)).prodCongr
        (Homeomorph.refl unitInterval)).trans (W k)).trans
        (Homeomorph.setCongr (by simp [O',hk] : closure (O k) = closure (O' k)))
  have hO' (k : κ) : IsOpen (O' k) ∧ closure (O' k) ⊆ interior R := by
    by_cases hk : k = i
    · subst k; simpa [O'] using (show IsOpen Oc ∧ closure Oc ⊆ interior R from
        ⟨hOc,hcl.trans (interior_mono hCR)⟩)
    · simpa [O',Function.update_of_ne hk] using (show IsOpen (O k) ∧ closure (O k) ⊆ interior R from ⟨hO k,hOR k⟩)
  have hsep (k : κ) (hk : k ≠ i) : Disjoint (closure Oc) (closure (O k)) := by
    apply disjoint_left.mpr
    intro x hxC hxk
    have eBC := (interior_mono hCA) (hcl hxC)
    have hAi := (cU4 hR
      (fun j : {j : κ // j ≠ i} => hO j.val)
      (fun j : {j : κ // j ≠ i} => hOR j.val)
      (fun j l hjl => hdis (Subtype.val_injective.ne hjl))).2.1
    exact (hAi.subset eBC).2 (mem_iUnion.mpr ⟨⟨k,hk⟩,hxk⟩)
  have aKY : Pairwise fun k l => Disjoint (closure (O' k)) (closure (O' l)) := by
    intro k l hkl
    by_cases hk : k = i
    · subst k
      simpa [O',Function.update_of_ne (Ne.symm hkl)] using hsep l (Ne.symm hkl)
    · by_cases hl : l = i
      · subst l; simpa [O',Function.update_of_ne hk] using (hsep k hk).symm
      · simpa [O',Function.update_of_ne hk,Function.update_of_ne hl] using hdis hkl
  have mFt : ∀ k z, (W' k z : X) ∈ O' k ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1 := by
    intro k z
    by_cases hk : k = i
    · subst k
      simpa [W',O',S',Homeomorph.setCongr,Equiv.setCongr,Equiv.subtypeEquivProp,
        Equiv.subtypeEquiv,Prod.map] using mFr
        (⟨z.1,by simpa [S'] using z.1.property⟩,z.2)
    · simpa [W',O',S',hk,Homeomorph.setCongr,Equiv.setCongr,Equiv.subtypeEquivProp,
        Equiv.subtypeEquiv,Prod.map] using amu k
        (⟨z.1,by simpa [S',Function.update_of_ne hk] using z.1.property⟩,z.2)
  have mFu : ∀ k z, (W' k z : X) ∈ S' k ↔ (z.2 : ℝ) = 1/2 := by
    intro k z
    by_cases hk : k = i
    · subst k
      simpa [W',O',S',Homeomorph.setCongr,Equiv.setCongr,Equiv.subtypeEquivProp,
        Equiv.subtypeEquiv,Prod.map] using mFs
        (⟨z.1,by simpa [S'] using z.1.property⟩,z.2)
    · simpa [W',O',S',hk,Homeomorph.setCongr,Equiv.setCongr,Equiv.subtypeEquivProp,
        Equiv.subtypeEquiv,Prod.map] using bkS k
        (⟨z.1,by simpa [S',Function.update_of_ne hk] using z.1.property⟩,z.2)
  have iNm (k : κ) : S' k ⊆ closure (O' k) := by
    by_cases hk : k = i
    · subst k; simpa [S',O'] using hScl
    · simpa [S',O',Function.update_of_ne hk] using hSC k
  have aoW : R \ ⋃ k, O' k = A \ Oc := by
    ext x
    simp only [A,O',mem_sdiff,mem_iUnion,Subtype.exists,not_exists]
    constructor
    · rintro ⟨hxR,xQ⟩
      refine ⟨⟨hxR,fun k hk => ?_⟩,?_⟩
      · simpa [Function.update_of_ne hk] using xQ k
      · simpa using xQ i
    · rintro ⟨⟨hxR,xQ⟩,hxC⟩
      refine ⟨hxR,fun k => ?_⟩
      by_cases hk : k = i
      · subst k; simpa using hxC
      · simpa [Function.update_of_ne hk] using xQ k hk
  have hAc : IsCompact A := (cU4 hR
    (fun j : {j : κ // j ≠ i} => hO j.val)
    (fun j : {j : κ // j ≠ i} => hOR j.val)
    (fun j l hjl => hdis (Subtype.val_injective.ne hjl))).1
  have b23 : j3 e A := akn.kbO O hR hO hOR hdis i
  have bwL : j3 e (A \ Oc) :=
    b23.aams hAc hC hCA hOc hcl b25
  have aatr : ank e f (A \ Oc) :=
    hno.mER (interior_subset.trans (hUC.trans interior_subset))
      (subset_closure.trans (hcl.trans interior_subset)) aatp
  let G : κ × Bool → Set X := fun j => if j.1 = i then D j.2 else B j
  let sG : ∀ j, oG e (G j) := fun j => by
    by_cases hj : j.1 = i
    · simpa [G,hj] using sD j.2
    · simpa [G,hj] using sB j
  have cgl (j : κ × Bool) : G j ⊆ closure (O' j.1) := by
    by_cases hj : j.1 = i
    · simpa [G,O',hj] using aBz j.2
    · simpa [G,O',Function.update_of_ne hj,hj] using hBsub j
  have e0d : Pairwise fun j l => Disjoint (G j) (G l) := by
    rintro ⟨j,b⟩ ⟨k,d⟩ hjk
    by_cases hkey : j = k
    · subst k
      have hbd : b ≠ d := fun h => hjk (by simp [h])
      by_cases hji : j = i
      · simpa [G,hji] using bbj hbd
      · simpa [G,hji] using avM hjk
    · exact (aKY hkey).mono (cgl (j,b)) (cgl (k,d))
  have gQN (k : κ) : frontier (O' k) = G (k,false) ∪ G (k,true) := by
    by_cases hk : k = i
    · subst k
      simpa [G,O'] using hOf
    · simpa [G,O',Function.update_of_ne hk,hk] using
        aanX O hR hO hOR hdis B hBsub aCk k
  have bpx : frontier (R \ ⋃ k, O' k) = frontier R ∪ ⋃ j, G j := by
    rw [(cU4 hR (fun k => (hO' k).1)
      (fun k => (hO' k).2) aKY).2.2.1]
    congr 1
    simp_rw [gQN]
    ext x
    simp only [mem_iUnion,mem_union,Prod.exists,Bool.exists_bool]
  refine ⟨Oc,Hc,sS',W',G,sG,hOc,hcl,mFr,mFs,hO',aKY,mFt,mFu,iNm,?_,
    ?_,aoW.symm ▸ hAc.diff hOc,aoW.symm ▸ bwL,aoW.symm ▸ aatr,e0d,cgl,bpx⟩
  · intro k hk z
    simp [W',S',O',hk,Homeomorph.setCongr,Equiv.setCongr,Equiv.subtypeEquivProp,
      Equiv.subtypeEquiv,Prod.map]
  · intro k l hkl
    exact (aKY hkl).mono (iNm k) (iNm l)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
theorem aaUe
    {E X ι : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Finite ι] [DecidableEq ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} {t : Finset E} (ht : t ∈ K.faces) (ht4 : t.card = 4)
    (D : ∀ f : ax2 K t, axw K g S f.1.1)
    (cut rim : ι → Set E) (j8 : ∀ i, c8 (ℝ × ℝ) (cut i) (rim i))
    (hsub : ∀ i, cut i ⊆ convexHull ℝ (t : Set E))
    (lW : ∀ i, cut i ∩ intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) = rim i)
    (hdis : Pairwise fun i j => Disjoint (cut i) (cut j))
    (aar : g '' (⋃ i, cut i) = S ∩ (g '' convexHull ℝ (t : Set E)))
    {B R : Set E} (hB : c8 (Fin 3 → ℝ) B R)
    (hR : R = B ∩ (intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) ∪ ⋃ i, cut i))
    (oL : ∀ i, (B ∩ cut i).Nonempty → cut i ⊆ R)
    (hcomp : ∀ x ∈ B \ g ⁻¹' S,
      connectedComponentIn (convexHull ℝ (t : Set E) \ g ⁻¹' S) x = B \ g ⁻¹' S)
    (l7 : ∀ (f : ax2 K t)
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f).arc i : Set E)),
      (x : E) ∈ B → ConnectedComponents.mk x ∉ (D f).exceptional) :
    Nat.card {i // cut i ⊆ R} = 2 := by
  classical
  let := K.bwK hK 3
  have hval := aaUf hgi ht ht4 D cut rim j8 hsub lW
    hdis aar hB hR oL hcomp l7
  let M (z : avy D B) := (D z.1.1).carrier z.1.2
  let L (z : avy D B) (b : Bool) := (D z.1.1).side z.1.2 b
  let r (z : avy D B) :=
    ((D z.1.1).arc ((D z.1.1).cap z.1.2 false) ∪
      (D z.1.1).arc ((D z.1.1).cap z.1.2 true)) ∪ (L z false ∪ L z true)
  let q (z : avy D B) (b : Bool) : Set E :=
    {(D z.1.1).edge z.1.2 b ((D z.1.1).lo z.1.2 b),
      (D z.1.1).edge z.1.2 b ((D z.1.1).hi z.1.2 b)}
  have hL (z : avy D B) (b : Bool) : c8 ℝ (L z b) (q z b) := by
    obtain ⟨hi,_,_,_,_,_,hlt,_⟩ := (D z.1.1).cc3 z.1.2 b
    exact bNe hlt ((D z.1.1).edge z.1.2 b) hi.injOn
  have dHY (x : E) (hx : x ∈ convexHull ℝ (t : Set E)) :
      x ∈ (⋃ i, cut i) ↔ g x ∈ S :=
    c40 K g hgi ht (iUnion_subset hsub) aar hx
  have hcover := mMR hgi ht ht4 D
    hB.isCompact.isClosed hcomp hR dHY l7
  have hinc : B ∩ (⋃ i, cut i) = ⋃ i : {i // cut i ⊆ R}, cut i := by
    ext x
    constructor
    · rintro ⟨hxB,hxc⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxc
      exact mem_iUnion.mpr ⟨⟨i,oL i ⟨x,hxB,hi⟩⟩,hi⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact ⟨hB.1 (i.2 hi),mem_iUnion.mpr ⟨i,hi⟩⟩
  rw [hinc] at hcover
  have iP8 (i : {i // cut i ⊆ R}) : cut i ∩ (⋃ z : avy D B, M z) ⊆ rim i := by
    rintro x ⟨hxi,hxM⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp hxM
    apply (lW i).subset
    refine ⟨hxi,?_⟩
    have n8 : convexHull ℝ (z.1.1.1.1 : Set E) ⊆
        intrinsicFrontier ℝ (convexHull ℝ (t : Set E)) := by
      apply (K.indep ht).bGV
      refine Finset.ssubset_iff_subset_ne.mpr ⟨z.1.1.2,?_⟩
      intro he
      have hc := congrArg Finset.card he
      rw [z.1.1.1.2.2,ht4] at hc
      omega
    exact n8 ((D z.1.1).fuk z.1.2 hz)
  exact aaUg K ht ht4 hB
    (fun i : {i // cut i ⊆ R} => cut i) (fun i => rim i) (fun i => j8 i)
    (fun i j hij => hdis (fun he => hij (Subtype.ext he))) M r
    (fun z => (D z.1.1).e1Q z.1.2) L q hL
    (fun z b => (D z.1.1).cVD z.1.2 b)
    (fun z => (D z.1.1).eg3 z.1.2) hval.1 hval.2 hcover iP8
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qYb
    {E : Type*} [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {L : Set E} {p q : E} (hpq : p ≠ q) (hL : L = segment ℝ p q) :
    ∃ d : I ≃ₜ L, d.f8 ∧ ∀ t : I, (d t : E) = AffineMap.lineMap p q (t : ℝ) := by
  obtain ⟨K,_,hK,hKs,_,_⟩ :=
    (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).aN8
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap p q
  have hf : fF f I := ⟨K,hK,hKs,K.wY f⟩
  have himage : f '' I = L := by
    rw [hL,segment_eq_image_lineMap]
    rfl
  have hex := hf.akI (AffineMap.lineMap_injective ℝ hpq).injOn
  rw [himage] at hex
  exact hex
theorem axw.qYc
    {E X : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (k : D.aP7) (b : Bool)
    {p q : E} (hL : c8 ℝ (D.side k b) {p,q}) :
    D.side k b = segment ℝ p q := by
  obtain ⟨hei,_,_,_,_,_,hlohi,_⟩ := D.cc3 k b
  have hstd := bNe hlohi (D.edge k b) hei.injOn
  have hpair := hL.fus hstd
  have kH : D.side k b = segment ℝ (D.edge k b (D.lo k b)) (D.edge k b (D.hi k b)) := by
    change D.edge k b '' Icc (D.lo k b) (D.hi k b) = _
    rw [←segment_eq_Icc hlohi.le]
    exact image_segment ℝ (D.edge k b).toAffineMap _ _
  rcases pair_eq_pair_iff.mp hpair with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · simpa only [hp,hq] using kH
  · simpa only [hp,hq,segment_symm] using kH
theorem axw.aaUD
    {E X : Type*} [Qc E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X} {s : Finset E}
    (D : axw K g S s) (k : D.aP7) :
    ∃ p : Bool → Bool → E,
      (∀ b, p b false ≠ p b true) ∧
      (∀ b, c8 ℝ (D.side k b) {p b false,p b true}) ∧
      (∀ a, c8 ℝ (D.arc (D.cap k a)) {p false a,p true a}) ∧
      (∀ a b, D.arc (D.cap k a) ∩ D.side k b = {p b a}) ∧
      ∃ G : Square ≃ₜ D.carrier k, G.f8 ∧
        (∀ z, (G z : E) ∈ D.arc (D.cap k false) ↔ (z : ℝ × ℝ).2 = 0) ∧
        (∀ z, (G z : E) ∈ D.arc (D.cap k true) ↔ (z : ℝ × ℝ).2 = 1) ∧
        (∀ b z, (G z : E) ∈ D.side k b ↔ (z : ℝ × ℝ).1 = if b then 1 else 0) ∧
        ∀ b t, (G (ag3 b t) : E) = AffineMap.lineMap (p b false) (p b true) (t : ℝ) := by
  obtain ⟨p,hp,hL,aPM,kS⟩ := D.mMX k
  choose d hd aSG using fun b => qYb (hp b)
    (D.qYc k b (hL b))
  have h0 (b : Bool) : (d b 0 : E) = p b false := by
    simpa using aSG b 0
  have h1 (b : Bool) : (d b 1 : E) = p b true := by
    simpa using aSG b 1
  have hneq (a : Bool) : p false a ≠ p true a := by
    intro he
    have hlf : p false a ∈ D.side k false :=
      ((kS a false).symm.subset rfl).2
    have hrt : p true a ∈ D.side k true := ((kS a true).symm.subset rfl).2
    exact disjoint_left.mp (D.eg3 k) hlf (he.symm ▸ hrt)
  obtain ⟨G,hG,hGl,hGr,hGW,hGZ,hGL,hGR⟩ := aaTA
    (D.e1Q k) (aPM false) (aPM true) (hneq false) (hneq true)
    (d false) (d true) (hd false) (hd true) (h0 false) (h1 false) (h0 true) (h1 true)
    (D.mMH (D.qXG k)) (D.eg3 k)
    (kS false false) (kS false true) (kS true false) (kS true true)
  refine ⟨p,hp,hL,aPM,kS,G,hG,hGW,hGZ,?_,?_⟩
  · intro b z
    cases b
    · exact hGL z
    · exact hGR z
  · intro b t
    cases b
    · exact (hGl t).trans (aSG false t)
    · exact (hGr t).trans (aSG true t)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab6V
    {E ι κ : Type*} [TopologicalSpace E] [Zero E]
    (e : ι → OpenPartialHomeomorph X0 V3) (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F0 : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} (heR : j3 e R)
    {cut alpha beta : ℝ}
    (ha : cut < alpha) (hab : alpha ≤ beta) (hb : beta < cut + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X0)
    (hc : ContinuousOn c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (ad7 : ∀ x : K, ∀ t ∈ Icc (-r) r,
      (Q0 (q5 phi (c (x, t)))).1 = g x) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      (∀ theta ∈ ({a, b} : Set ℝ), bEk e R phi (theta : C0)) ∧
      ∃ (psi : C(H0, H0)) (A : Set X0), IsCompact A ∧ A ⊆ interior R ∧
        (∀ x ∉ A, q5 psi x = q5 phi x) ∧
        rG psi = rG phi ∧
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
        (∀ side : Bool,
          let N := R ∩ wM psi ⁻¹'
            AddCircle.nV p (if side then b else a) (if side then a + p else b)
          j3 e N ∧ frontier N = (N ∩ frontier R) ∪
            ((R ∩ wM psi ⁻¹' {(a : C0)}) ∪
              (R ∩ wM psi ⁻¹' {(b : C0)})) ∧
          ∀ theta ∈ ({a, b} : Set ℝ),
            let S := R ∩ wM psi ⁻¹' {(theta : C0)}
            ∃ hSN : S ⊆ N, ∀ x : S,
              Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
        ∀ theta ∈ ({a, b} : Set ℝ),
          let S := R ∩ wM psi ⁻¹' {(theta : C0)}
          S.Nonempty ∧ ∀ x : S,
            Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x) ∧
            Function.Injective (FundamentalGroup.map (bnJ psi R theta) x) ∧
            IsCyclic (FundamentalGroup S x) := by
  obtain ⟨a, ha', b, hb', hreg, psi, A, hA, hAR, nT, hnormal, aad, aXE, ⟨auY⟩,
    b3G, aJO, aQt⟩ :=
    ab6W e d hd phi jw F0 heR
      hK hne hr c hc hi ho hzero kH g hg ad7
  have nbi : R ⊆ rG psi ⁻¹' AddCircle.nV p alpha beta := by
    rw [hnormal]
    exact hR
  refine ⟨a, ha', b, hb', hreg, psi, A, hA, hAR, nT, hnormal, aad, aXE, ⟨auY⟩,
    b3G, aJO, ?_⟩
  intro theta lX
  obtain ⟨hS, hSR⟩ := aQt theta lX
  refine ⟨hS, fun x => ?_⟩
  have agL := ab6X
    psi auY ha hab hb nbi theta a2j hSR x
  let : IsCyclic (FundamentalGroup C0 (bnJ psi R theta x)) :=
    acr.iZV p (by norm_num) _
  exact ⟨hSR x, agL, isCyclic_of_injective
    (FundamentalGroup.map (bnJ psi R theta) x) agL⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY
theorem rq8
    {E X : Type*} [Qb E] [T2Space E]
    [Qb X] [T2Space X] {p : ℝ} [Fact (0 < p)]
    (q : C(X, Qd p)) {cut a b : ℝ}
    (ha : cut < a) (hab : a < b) (hb : b < cut + p)
    {P : Set X} (hP : Qe P)
    (f91 : P ⊆ q ⁻¹' AddCircle.nV p a b)
    {K : Set E} (hK : Qe K) (hne : K.Nonempty)
    (c : E × ℝ → X) {r : ℝ} (hr : 0 < r) (side : Bool)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier P)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ P ↔ 0 ≤ z.2)
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (zW : ∀ z ∈ K ×ˢ Icc (-r) 0,
      q (c z) = ((if side then b - z.2 else a + z.2 : ℝ) : Qd p)) :
    ∃ (D : Set X) (u v lambda : ℝ),
      Qe D ∧ P ⊆ interior D ∧ cut < u ∧ v < cut + p ∧ lambda ∈ Icc u v ∧
      (a : Qd p) ≠ (lambda : Qd p) ∧
      (b : Qd p) ≠ (lambda : Qd p) ∧
      D ⊆ q ⁻¹' AddCircle.nV p u v ∧
      (∀ x ∈ frontier D, q x = (lambda : Qd p)) ∧
      ((q ⁻¹' {(a : Qd p), (b : Qd p)}) ∩ interior D).Nonempty := by
  let eps := min r (min (a - cut) (cut + p - b)) / 2
  have oQ : 0 < eps := half_pos (lt_min hr (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)))
  have bxZ : eps < r := by
    have : 2 * eps ≤ r := by
      dsimp [eps]
      linarith [min_le_left r (min (a - cut) (cut + p - b))]
    linarith
  have afAy : eps < a - cut := by
    have := (min_le_right r (min (a - cut) (cut + p - b))).trans
      (min_le_left (a - cut) (cut + p - b))
    dsimp [eps] at *
    linarith
  have afAz : eps < cut + p - b := by
    have := (min_le_right r (min (a - cut) (cut + p - b))).trans
      (min_le_right (a - cut) (cut + p - b))
    dsimp [eps] at *
    linarith
  let D := P ∪ c '' (K ×ˢ Icc (-eps) 0)
  let lambda := if side then b + eps else a - eps
  have hu : cut < a - eps := by linarith
  have hv : b + eps < cut + p := by linarith
  have aaY : lambda ∈ Icc (a - eps) (b + eps) := by
    cases side <;> dsimp [lambda] <;> constructor <;> linarith
  have rq9 : lambda ∈ Ico cut (cut + p) :=
    ⟨(hu.le.trans aaY.1), by linarith [aaY.2]⟩
  have hane : (a : Qd p) ≠ (lambda : Qd p) := by
    intro h
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a ∈ Ico cut (cut + p) from ⟨ha.le, by linarith⟩) rq9).mp h
    cases side <;> dsimp [lambda] at h <;> linarith
  have hbne : (b : Qd p) ≠ (lambda : Qd p) := by
    intro h
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show b ∈ Ico cut (cut + p) from ⟨by linarith, hb⟩) rq9).mp h
    cases side <;> dsimp [lambda] at h <;> linarith
  obtain ⟨hD, hPi, cW⟩ := ab3b hP hK c oQ bxZ
    (continuousOn_iff_continuous_domRestrict.mpr hi.continuous) hi hzero kH hopen
  have cQ : K ×ˢ Icc (-eps) 0 ⊆ K ×ˢ Icc (-r) 0 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  refine ⟨D, a - eps, b + eps, lambda, hD, hPi, hu, hv, aaY, hane, hbne, ?_, ?_, ?_⟩
  · rintro x (hx | ⟨z, hz, rfl⟩)
    · obtain ⟨t, ht, htq⟩ := f91 hx
      exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, htq⟩
    · change q (c z) ∈ AddCircle.nV p (a - eps) (b + eps)
      rw [zW z (cQ hz)]
      refine ⟨if side then b - z.2 else a + z.2, ?_, rfl⟩
      cases side <;> dsimp <;> constructor <;> linarith [hz.2.1, hz.2.2]
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := cW.subset hx
    have ht : z.2 = -eps := hz.2
    rw [zW z (cQ ⟨hz.1, by rw [ht]; exact ⟨le_rfl, neg_nonpos.mpr oQ.le⟩⟩), ht]
    cases side <;> simp [lambda, sub_eq_add_neg]
  · obtain ⟨z, hz⟩ := hne
    refine ⟨c (z, 0), ?_, hPi (hP.isClosed.frontier_subset
      (hzero.subset ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩))⟩
    change q (c (z, 0)) = (a : AddCircle p) ∨ q (c (z, 0)) = (b : AddCircle p)
    rw [zW (z, 0) ⟨hz, by linarith, le_rfl⟩]
    cases side <;> simp
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
theorem ab3o
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {base phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (cWZ : base.HomotopyRel phi B0)
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : a ∈ Ioo (p / 4) (p / 3))
    (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (hinj : ∀ x : frontier (rG phi ⁻¹' AddCircle.nV p a b),
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion _) x))
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (cL9 : ∀ i, ¬ Nonempty (oG e (lower.components i)))
    (c51 : ∀ i, ¬ Nonempty (oG e (upper.components i)))
    (b8c : ∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x))
    (b8d : ∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
    {E : Type*} [Qb E] [T2Space E]
    {P : Set X0} (hP : Qe P)
    (f91 : P ⊆ rG phi ⁻¹' AddCircle.nV p a b)
    {K : Set E} (hK : Qe K) (hne : K.Nonempty)
    (c : E × ℝ → X0) {r : ℝ} (hr : 0 < r) (side : Bool)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier P)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ P ↔ 0 ≤ z.2)
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (zW : ∀ z ∈ K ×ˢ Icc (-r) 0,
      rG phi (c z) = ((if side then b - z.2 else a + z.2 : ℝ) : C0)) :
    ∃ m, dKf e d base m ∧ m < lower.count + upper.count := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨D, u, v, lambda, hD, _, hu, hv, aaY, e4Z, e41, hrange,
      bbm, nZ⟩ :=
    rq8 (cut := 0) (rG phi)
      (by linarith [ha.1]) (by linarith [ha.2, hb.1]) (by linarith [hb.2])
      hP f91 hK hne c hr side hi hzero kH hopen zW
  exact rqS hI hd jw cWZ F
    ha hb he cW hinj lower upper cL9 c51 b8c b8d hD.isClosed
    (cut := 0) hu (by simpa using hv) aaY e4Z e41 hrange bbm
    (nZ.mono (inter_subset_inter_right _ interior_subset))
theorem ab3p
    {ι κ : Type*} {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {base phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (cWZ : base.HomotopyRel phi B0)
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {a b : ℝ} (ha : a ∈ Ioo (p / 4) (p / 3))
    (hb : b ∈ Ioo (2 * p / 3) (3 * p / 4))
    (he : j3 e (rG phi ⁻¹' AddCircle.nV p a b))
    (cW : frontier (rG phi ⁻¹' AddCircle.nV p a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)})
    (hinj : ∀ x : frontier (rG phi ⁻¹' AddCircle.nV p a b),
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion _) x))
    {a7o a7p : Set X0}
    (lower : arQ e a7o (rG phi ⁻¹' {(a : C0)}))
    (upper : arQ e a7p (rG phi ⁻¹' {(b : C0)}))
    (cL9 : ∀ i, ¬ Nonempty (oG e (lower.components i)))
    (c51 : ∀ i, ¬ Nonempty (oG e (upper.components i)))
    (b8c : ∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x))
    (b8d : ∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))
    {E : Type*} [Qb E] [T2Space E]
    {P : Set X0} (hP : Qe P)
    (f91 : P ⊆ rG phi ⁻¹' AddCircle.nV p b (a + p))
    {K : Set E} (hK : Qe K) (hne : K.Nonempty)
    (c : E × ℝ → X0) {r : ℝ} (hr : 0 < r) (side : Bool)
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier P)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ P ↔ 0 ≤ z.2)
    (hopen : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    (zW : ∀ z ∈ K ×ˢ Icc (-r) 0,
      rG phi (c z) =
        ((if side then a + p - z.2 else b + z.2 : ℝ) : C0)) :
    ∃ m, dKf e d base m ∧ m < lower.count + upper.count := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨D, u, v, lambda, hD, _, hu, hv, aaY, e41, e4Z, hrange,
      bbm, nZ⟩ :=
    rq8 (cut := (a + b) / 2)
      (rG phi)
      (by linarith [ha.2, hb.1]) (by linarith [ha.1, hb.2])
      (by linarith [ha.2, hb.1]) hP f91 hK hne c hr side hi hzero kH hopen zW
  have ab3q : (a : C0) ≠ (lambda : C0) := by
    simpa only [AddCircle.coe_add_period] using e4Z
  apply rqS hI hd jw cWZ F
    ha hb he cW hinj lower upper cL9 c51 b8c b8d hD.isClosed
    hu hv aaY ab3q e41 hrange bbm
  obtain ⟨x, hx, hxD⟩ := nZ
  refine ⟨x, ?_, interior_subset hxD⟩
  rcases hx with hx | hx
  · exact Or.inr hx
  · exact Or.inl (by simpa only [mem_singleton_iff, AddCircle.coe_add_period] using hx)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option maxHeartbeats 800000
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
open Classical in
theorem ab2u {ι κ : Type*}
    (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hI : alo e (p7 (Fin 0) (Fin 3) L0))
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0) :
    ∃ n, (∀ m, dKf e d phi m → n ≤ m) ∧
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ psi : C(H0, H0),
        aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
        Nonempty (phi.HomotopyRel psi B0) ∧
        Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
        let q := rG psi
        let R := q ⁻¹' AddCircle.nV p a b
        j3 e R ∧ frontier R = q ⁻¹' {(a : C0), (b : C0)} ∧
        alo e R ∧ alo e (interior R)ᶜ ∧
        (∀ x : frontier R, Function.Injective
          (FundamentalGroup.map (VanKampen.inclusion (frontier R)) x)) ∧
        (∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X0)), ∀ x : T,
          Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x)) ∧
        (∀ theta ∈ ({(a : C0), (b : C0)} : Set C0),
          ∀ x : q ⁻¹' {theta}, Function.Injective (FundamentalGroup.map
            (VanKampen.inclusion (q ⁻¹' {theta})) x)) ∧
        (∃ (a7o a7p : Set X0)
          (lower : arQ e a7o (q ⁻¹' {(a : C0)}))
          (upper : arQ e a7p (q ⁻¹' {(b : C0)})),
          lower.count + upper.count = n ∧
          (∀ i, ¬ Nonempty (oG e (lower.components i))) ∧
          (∀ i, ¬ Nonempty (oG e (upper.components i))) ∧
          (∀ i (x : lower.components i), Nontrivial (FundamentalGroup (lower.components i) x)) ∧
          (∀ i (x : upper.components i), Nontrivial (FundamentalGroup (upper.components i) x))) ∧
        ∃ (s : Finset R) (rho : ℝ), 0 < rho ∧
          ∀ theta ∈ ({a, b} : Set ℝ),
            ∃ (J : SimplicialComplex ℝ (s → ℝ × V3))
              (H : J.space ≃ₜ (q ⁻¹' {(theta : C0)} : Set X0))
              (c : (s → ℝ × V3) × ℝ → X0),
              J.faces.Finite ∧
              e5 e c (J.space ×ˢ Icc (-rho) rho) ∧
              IsEmbedding (fun z : J.space ×ˢ Icc (-rho) rho => c z) ∧
              (∀ x : J.space, c ((x : s → ℝ × V3), 0) = H x) ∧
              (∀ eps : ℝ, 0 < eps → eps ≤ rho →
                IsOpen (c '' (J.space ×ˢ Ioo (-eps) eps))) ∧
              (∀ x : J.space, ∀ t ∈ Icc (-rho) rho,
                Q0 (q5 psi (c ((x : s → ℝ × V3), t))) =
                  ((Q0 (q5 psi (H x))).1,
                    (theta : C0) + (((if theta = a then 1 else -1) * t : ℝ) : C0))) ∧
              ∃ u : J.lJ.pZ.ConnectedComponent →
                  (ℝ × ℝ) → (s → ℝ × V3),
                ∀ D, fF (u D) (Icc 0 64 ×ˢ Icc 0 64) ∧
                  u D '' (Icc 0 64 ×ˢ Icc 0 64) = (J.abX D).space ∧
                  ∀ z w : aqa.Square 64,
                    u D (z.1, z.2) = u D (w.1, w.2) ↔
                      aqa.projection 64 z = aqa.projection 64 w := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  let : CompactSpace X0 := isCompact_univ_iff.mp a09
  obtain ⟨n, hmin, a, ha, b, hb, psi, aad, aXE, auY,
    he, cW, _, _, hIR, hIS, gdg, ao6, aQt,
    ⟨a7o, a7p, lower, upper, hcount, cL9, c51, gYb, gYc⟩,
    s, rho, jD, bJL⟩ :=
    ab2v e d hI hd phi jw F
  have hab : a < b := by linarith [ha.2, hb.1]
  have haI : a ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith [ha.1, ha.2]
  have hbI : b ∈ Ico (0 : ℝ) (0 + p) := by constructor <;> linarith [hb.1, hb.2]
  have hne : (a : C0) ≠ (b : C0) :=
    fun h => hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico haI hbI).mp h)
  have hclosed (t : C0) : IsClosed (rG psi ⁻¹' {t}) :=
    isClosed_singleton.preimage (rG psi).continuous
  have hdis : Disjoint (rG psi ⁻¹' {(a : C0)})
      (rG psi ⁻¹' {(b : C0)}) := by
    exact (disjoint_singleton.mpr hne).preimage _
  have hsplit : frontier (rG psi ⁻¹'
      AddCircle.nV p a b) =
      (rG psi ⁻¹' {(a : C0)}) ∪
        (rG psi ⁻¹' {(b : C0)}) := by
    rw [cW]
    ext x
    simp
  refine ⟨n, hmin, a, ha, b, hb, psi, aad, aXE, auY,
    he, cW, hIR, hIS, gdg, ao6,
    (fun theta lX x => (aQt theta lX x).1),
    ⟨a7o, a7p, lower, upper, hcount, cL9, c51, gYb, gYc⟩,
    s, rho, jD, ?_⟩
  intro theta lX
  obtain ⟨J, H, c, K, hJ, _, hKs, hc, hi, hzero, hopen, _, ad7, _⟩ :=
    bJL theta lX
  have hc' : e5 e c (J.space ×ˢ Icc (-rho) rho) := hKs ▸ hc
  have hi' : IsEmbedding (fun z : J.space ×ˢ Icc (-rho) rho => c z) := by
    exact hi.comp ((Homeomorph.setCongr hKs.symm).isEmbedding)
  refine ⟨J, H, c, hJ, hc', hi', hzero, hopen, ad7, ?_⟩
  rcases lX with lX | lX
  · have fKG : theta = a := lX
    subst theta
    exact he.rqF he.closed.isCompact
      (hclosed a) (hclosed b) hdis hsplit lower gYb gdg
      J hJ jD.le c hc' H hzero
  · have fKG : theta = b := lX
    subst theta
    exact he.rqF he.closed.isCompact
      (hclosed b) (hclosed a) hdis.symm (hsplit.trans (union_comm _ _)) upper gYc gdg
      J hJ jD.le c hc' H hzero
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abXY
    {α β : Type*} (e : α → OpenPartialHomeomorph X V3)
    (d : β → OpenPartialHomeomorph X V3)
    (hd : aex (Fin 1) (Fin 2) L d)
    (phi : C(H, H))
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
      ∃ (eta : C(H, H)) (K : Set X), IsCompact K ∧ K ⊆ interior R ∧
        (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ K →
          eta x = phi x) ∧
        aa8 e d (acD (Fin 1) (Fin 2) L eta) ∧
        Nonempty (phi.HomotopyRel eta B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel eta B) ∧
        eta ⁻¹' B = phi ⁻¹' B ∧
        (∀ theta ∈ ({a, b} : Set ℝ), ∀ x : v7 eta (theta : C),
          Function.Injective (FundamentalGroup.map
            (VanKampen.inclusion (v7 eta (theta : C))) x)) ∧
        ∀ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
          let N := wQ eta uv.1 uv.2
          IsCompact N ∧ ∃ _he : j3 e N,
            frontier N = (N ∩ frontier R) ∪
              (v7 eta (uv.1 : C) ∪ v7 eta (uv.2 : C)) ∧
            ∀ theta ∈ ({uv.1, uv.2} : Set ℝ),
              (∃ hSN : v7 eta (theta : C) ⊆ N,
                ∀ x : v7 eta (theta : C),
                  Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x)) ∧
              ∀ x ∈ v7 eta (theta : C) ∩ frontier R,
                ∃ (psi lambda : V3 →ᴬ[ℝ] ℝ) (w v : V3)
                    (G : OpenPartialHomeomorph X V3),
                  psi.contLinear w = 1 ∧ psi.contLinear v = 0 ∧ lambda.contLinear v = 1 ∧
                  x ∈ G.source ∧ psi (G x) = 0 ∧
                  (∀ i, (e i).symm.trans G ∈ jz V3) ∧
                  (∀ y ∈ G.source, y ∈ N ↔ 0 ≤ psi (G y)) ∧
                  (∀ y ∈ G.source, y ∈ N ∩ frontier R ↔
                    psi (G y) = 0 ∧ 0 ≤ lambda (G y)) ∧
                  ∀ y ∈ G.source, y ∈ v7 eta (theta : C) ↔
                    psi (G y) = 0 ∧ lambda (G y) ≤ 0 := by
  classical
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : TopologicalSpace.MetrizableSpace
      ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.metrizableSpace
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨a, haI, b, hbI, eta, K, hK, hKR, nT, jh, buz, ⟨bh8⟩, hB, aJO⟩ :=
    abY3 e d hd phi jw F0
  have ha : 0 < a := by linarith [haI.1]
  have hab : a < b := by linarith [haI.2, hbI.1]
  have hb : b < p := by linarith [hbI.2]
  let A := v7 eta (a : C)
  let B' := v7 eta (b : C)
  let N := wQ eta a b
  let M := wQ eta b (a + p)
  obtain ⟨hcover, nZ⟩ := ko3 eta ha hab hb
  have hinj := m74 e
    (a7n eta a b) (a7n eta b (a + p))
    hcover nZ
    ((ko5 eta (a : C) bh8).mono subset_union_left)
    isClosed_frontier (b3K eta (a : C)).isClosed
    (b3K eta (b : C)).isClosed
    (m73 eta ha hab hb) (by
      intro T hT
      obtain ⟨uv, huv, rfl⟩ : ∃ uv ∈ ({(a, b), (b, a + p)} : Set (ℝ × ℝ)),
          T = wQ eta uv.1 uv.2 := by
        rcases hT with rfl | rfl
        · exact ⟨(a, b), Or.inl rfl, rfl⟩
        · exact ⟨(b, a + p), Or.inr rfl, rfl⟩
      obtain ⟨hTc, he, hf, hp⟩ := aJO uv huv
      have rP : v7 eta (uv.1 : C) ∪ v7 eta (uv.2 : C) = A ∪ B' := by
        rcases huv with rfl | rfl
        · rfl
        · simp only [AddCircle.coe_add_period, A, B', union_comm]
      refine ⟨hTc, he, hf.trans (by rw [rP]), ?_⟩
      intro P hP
      obtain ⟨theta, lX, rfl⟩ : ∃ theta ∈ ({uv.1, uv.2} : Set ℝ),
          P = v7 eta (theta : C) := by
        rcases huv with rfl | rfl
        · rcases hP with rfl | rfl
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr rfl, rfl⟩
        · rcases hP with rfl | rfl
          · exact ⟨a + p, Or.inr rfl, by simp only [AddCircle.coe_add_period]⟩
          · exact ⟨b, Or.inl rfl, rfl⟩
      refine ⟨(hp theta lX).1, ?_⟩
      intro x hx
      obtain ⟨psi, lambda, w, v, G, hpw, hpv, hlv, hxG, _, _, hGT, _, hGP⟩ :=
        (hp theta lX).2 x hx
      exact ⟨psi, lambda, w, v, G, hpw, hpv, hlv, hxG, hGT, hGP⟩)
  refine ⟨a, haI, b, hbI, eta, K, hK, hKR, nT, jh, buz, ⟨bh8⟩, hB, ?_, aJO⟩
  intro theta lX x
  have hP : v7 eta (theta : C) ∈ ({A, B'} : Set (Set X)) := by
    rcases lX with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hPR, hpi⟩ := hinj _ hP
  have heq : VanKampen.inclusion (v7 eta (theta : C)) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X)).comp (ContinuousMap.inclusion hPR) := rfl
  rw [heq, FundamentalGroup.map_comp]
  exact (rnQ _).comp (hpi x)
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
open PoincareMT.aY PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
namespace Geometry.aaU.a8u
local notation "T" => br9
local notation "D" => bw7
variable {U M ι : Type*} [Qc U] [Qf ℝ U]
  [Qb M] {e : ι → Qa M (Fin 3 → ℝ)}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s : Stage e S f r C} {R : Set M} {F : Bool → Set M}
theorem rBT
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (K : aH5 s.charts A.map (T \ interior D)
      (frontier T ∪ frontier D) (s.projection ⁻¹' R))
    (i : K.Index) (nZ : (K.pieces i ∩ frontier T).Nonempty) :
    ∃ B : a8u s R F, B.bVm < A.bVm := by
  classical
  by_cases hinner : (K.pieces i ∩ frontier D).Nonempty
  · exact A.acyT he hF hopen hdis K i nZ hinner
  · exact A.acyU he hF hopen hdis K i nZ
      (disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hinner))
theorem acyV
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) (hpos : 0 < A.bVm) :
    ∃ B : a8u s R F, B.bVm < A.bVm := by
  rcases A.acyS hpos with ⟨K, i, hi⟩ | ⟨B, hB, K, i, hi⟩
  · exact A.rBT he hF hopen hdis K i hi
  · obtain ⟨E, hE⟩ := B.rBT he
      (fun b ↦ hF (!b)) (fun b ↦ hopen (!b)) (by simpa using hdis.symm) K i hi
    obtain ⟨_, B', _, _, _, _, _, hB', _⟩ := E.rBR
    have hh : ∃ V : a8u s R (fun b ↦ F (!(!b))),
        V.bVm < A.bVm := by
      refine ⟨B', ?_⟩
      rw [hB']
      exact hE.trans_eq hB
    have hmarks : (fun b ↦ F (!(!b))) = F := by
      funext b
      cases b <;> rfl
    rw [hmarks] at hh
    exact hh
theorem acyW
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    ∃ B : a8u s R F, B.bVm = 0 := by
  obtain ⟨B, aFM⟩ := A.acyX
  refine ⟨B, ?_⟩
  by_contra hzero
  obtain ⟨V, hV⟩ := B.acyV he hF hopen hdis (Nat.pos_of_ne_zero hzero)
  exact (Nat.not_lt_of_ge (aFM V)) hV
theorem acyJ
    (A : a8u s R F) (he : j3 e R)
    (hF : ∀ b, F b ⊆ frontier R)
    (hopen : ∀ b, IsOpen ((Subtype.val : frontier R → M) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true)) :
    Nonempty (bVl s R F) := by
  obtain ⟨B, hB⟩ := A.acyW he hF hopen hdis
  exact B.acyF he hB
end Geometry.aaU.a8u
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
theorem mJW
    {L d : ℝ} {A : Set P2} (hd : 0 < d) (oT : 4 * d < L)
    (B : azb L d A) {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (agG : (fun p : m9 L d => (B.chart p : P2)) ''
      {p | depth L p = 0} = P.boundary ℝ) :
    closure B.inner.inside ⊆ P.inside ∧
      closure B.outer.inside ⊆ closure P.inside ∪ A := by
  let b := aeD L 0 \ interior (aeD L d)
  have hb (x : P2) : x ∈ b ↔ 0 ≤ depth L x ∧ depth L x ≤ d := by
    simp only [b, mem_sdiff, a0d, bgn, not_lt]
  have hbA : b ⊆ m9 L d := by
    intro x hx
    exact arO.mpr ⟨by linarith [(hb x).mp hx], ((hb x).mp hx).2⟩
  have ake : aeD L d ⊆ interior (aeD L 0) := by
    intro x hx
    rw [bgn]
    exact hd.trans_le ((a0d L d x).mp hx)
  obtain ⟨c,hc,_,_⟩ := dYu
    (brN (by linarith : 2 * d < L))
    (brN (by linarith : 2 * 0 < L))
    ake (L := 8) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨_,⟨K,hK,hKs,_⟩,_⟩ := hc.symm
  obtain ⟨f,hf,hcf⟩ := B.bwT
  have hfi : InjOn f (m9 L d) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (B.chart.injective (Subtype.ext
      ((hcf ⟨x,hx⟩).trans (heq.trans (hcf ⟨y,hy⟩).symm))))
  have hfb : fF f b := by
    have h := hf.restrict K hK (hKs.subset.trans hbA)
    rwa [hKs] at h
  obtain ⟨e,he,hef⟩ := hfb.akI (hfi.mono hbA)
  have hcover : aeD L d ∪ b = aeD L 0 := by
    ext x
    rw [mem_union, a0d, hb, a0d]
    constructor
    · rintro (hx | hx) <;> linarith
    · intro hx
      by_cases h : d ≤ depth L x
      · exact Or.inl h
      · exact Or.inr ⟨hx,le_of_not_ge h⟩
  have ajN : aeD L d ∩ b = frontier (aeD L d) := by
    ext x
    rw [mem_inter_iff, a0d, hb, bey]
    constructor
    · intro hx; linarith
    · intro hx; exact ⟨hx.ge,by linarith,hx.le⟩
  have lW : frontier (aeD L 0) ⊆ b := by
    intro x hx
    rw [hb, (bey L 0 x).mp hx]
    exact ⟨le_rfl,hd.le⟩
  have heval (x : b) : (e x : P2) = B.chart ⟨x,hbA x.property⟩ :=
    (hef x).trans (hcf ⟨x,hbA x.property⟩).symm
  have hmem (x : b) : (x : P2) ∈ frontier (aeD L d) ↔
      (e x : P2) ∈ B.inner.boundary ℝ := by
    rw [heval, B.beE, bey]
  have hcap : closure B.inner.inside ∩ f '' b = B.inner.boundary ℝ := by
    ext y
    constructor
    · rintro ⟨hy,⟨x,hx,rfl⟩⟩
      have hv : f x ∈ A := (hcf ⟨x,hbA hx⟩) ▸ (B.chart ⟨x,hbA hx⟩).property
      rw [B.carrier] at hv
      rw [closure_eq_self_union_frontier, B.inner.aDc B.aGu
        B.aGv] at hy
      exact hy.resolve_left hv.2
    · intro hy
      have hcI := B.inner.aK1 B.aGu B.aGv
      have hyA : y ∈ A := by
        rw [B.carrier]
        exact ⟨subset_closure (B.nested (hcI.1 hy)), fun h => h.1 hy⟩
      let p := B.chart.symm ⟨y,hyA⟩
      have hp : (B.chart p : P2) = y := congrArg Subtype.val (B.chart.apply_symm_apply _)
      have dHP := (B.beE p).mp (hp.symm ▸ hy)
      exact ⟨hcI.1 hy,⟨p,(hb p).mpr ⟨by linarith,dHP.le⟩,(hcf p).symm.trans hp⟩⟩
  have himage : f '' frontier (aeD L 0) = P.boundary ℝ := by
    rw [← agG]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hbA (lW hx)⟩,(bey L 0 x).mp hx,hcf _⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,(bey L 0 p).mpr hp,(hcf p).symm⟩
  have hdis : Disjoint (B.inner.boundary ℝ) (P.boundary ℝ) := by
    apply Set.disjoint_left.mpr
    intro y hy hq
    rw [← agG] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    have hh := (B.beE p).mp hy
    change depth L p = 0 at hp
    linarith
  have hball : c8 P2 (aeD L d ∪ b)
      (frontier (aeD L 0)) := hcover.symm ▸
    brN (by linarith : 2 * 0 < L)
  obtain ⟨hinner,_⟩ := q9b hball
    (brN (by linarith : 2 * d < L)) ajN lW
    B.inner P B.aGu B.aGv hP hPi hdis e he hmem hcap hef himage
  refine ⟨hinner,?_⟩
  intro x hx
  by_cases hi : x ∈ B.inner.inside
  · exact Or.inl (subset_closure (hinner (subset_closure hi)))
  · exact Or.inr (B.carrier.symm ▸ And.intro hx hi)
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ _root_.dO
namespace PoincareMT.aY.dO.Annuli.aH2
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def cM7 : C3 ≃L[ℝ] C3 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)
theorem i2B (z : C3) : cM7 z = ((z.1.1,-z.1.2),z.2) := rfl
theorem gZe (L d : ℝ) (z : C3) :
    cM7 z ∈ aeU L d ↔ z ∈ aeU L d := by
  change ((-d ≤ z.1.1 ∧ z.1.1 ≤ d) ∧ (-d ≤ -z.1.2 ∧ -z.1.2 ≤ d)) ∧
    (0 ≤ z.2 ∧ z.2 ≤ 4 * L) ↔ _
  simp only [aeU,mem_prod,mem_Icc]
  constructor <;> intro h <;> exact ⟨⟨h.1.1,⟨by linarith [h.1.2.2],by linarith [h.1.2.1]⟩⟩,h.2⟩
theorem acqI (L d : ℝ) :
    cM7 '' aeU L d = aeU L d := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (gZe L d z).mpr hz
  · intro z hz
    refine ⟨cM7 z,(gZe L d z).mpr hz,?_⟩
    simp only [i2B,neg_neg]
theorem acqJ
    {F X ι : Type*} [Qc F] [Qf ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qa X F) {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qd (4 * L)) = (w.2 : Qd (4 * L))) :
    e5 e (τ ∘ cM7) (aeU L d) ∧
      (τ ∘ cM7) '' aeU L d = τ '' aeU L d ∧
      ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        (τ ∘ cM7) z = (τ ∘ cM7) w ↔
          z.1 = w.1 ∧ (z.2 : Qd (4 * L)) = (w.2 : Qd (4 * L)) := by
  have hmap : MapsTo cM7 (aeU L d) (aeU L d) :=
    fun z hz => (gZe L d z).mpr hz
  have hPL : e5 e (τ ∘ cM7) (aeU L d) := by
    have hI := aa2 (show -d < d by linarith)
    have agg := (hI.prod hI).prod (aa2 (show 0 < 4 * L by positivity))
    obtain ⟨_,_,_,_,_,c,hc,_⟩ := agg
    obtain ⟨_,⟨K,hK,hKs,_⟩,_⟩ := hc
    have hp : fF cM7 K.space :=
      ⟨K,hK,rfl,K.wY cM7.toContinuousLinearMap.toContinuousAffineMap⟩
    have hh := hτ.afH K hK hp (fun z hz => hmap (hKs.subset hz))
    simpa only [aeU,hKs] using hh
  refine ⟨hPL,?_,?_⟩
  · rw [image_comp,acqI]
  · intro z hz w hw
    change τ (cM7 z) = τ (cM7 w) ↔ _
    rw [abD _ (hmap hz) _ (hmap hw)]
    change (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.neg ℝ)) z.1 =
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)) w.1 ∧ _) ↔ _
    rw [((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)).injective.eq_iff]
    rfl
end PoincareMT.aY.dO.Annuli.aH2
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
structure af0
    {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (R W : Set X)
    (S T C D : Set P2) (f₀ f₁ : P2 → X) where
  first : P2 → P2
  second : P2 → P2
  map : C3 → X
  cVp : fF first source
  cVq : fF second source
  dgz : IsEmbedding (fun p : source => first p)
  dgA : IsEmbedding (fun p : source => second p)
  ciU : MapsTo first source S
  cEi : MapsTo second source T
  pl : e5 e map iG
  embedding : IsEmbedding (fun p : iG => map p)
  cwC : MapsTo map iG R
  dX4 : MapsTo map iG W
  cwD : ∀ p ∈ source, f₀ (first p) = map (aIu false p)
  cEj : ∀ p ∈ source, f₁ (second p) = map (aIu true p)
  d0w : S ∩ f₀ ⁻¹' (map '' iG) = first '' source
  d0x : T ∩ f₁ ⁻¹' (map '' iG) = second '' source
  b3j : first '' arm 0 = C
  ciV : second '' arm 0 = D
  cVr : ∀ z ∈ iG, map z ∈ f₀ '' S ↔ z.1.2 = z.1.1
  cVs : ∀ z ∈ iG, map z ∈ f₁ '' T ↔ z.1.2 = -z.1.1
  brS : ∀ z ∈ iG, map z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1
theorem acpf
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ f : P2 → X}
    (a : P2 ≃ᴬ[ℝ] P2) (hdis : Disjoint S (a '' T))
    (a4Y : EqOn f f₀ S) (beD : ∀ x ∈ T, f (a x) = f₁ x)
    (c : Bool → P2 → P2) (τ : C3 → X)
    (hc : ∀ j, fF (c j) source ∧
      IsEmbedding (fun p : source => c j p))
    (hc₀ : MapsTo (c false) source S) (hc₁ : MapsTo (c true) source (a '' T))
    (hτ : e5 e τ iG) (hτi : IsEmbedding (fun z : iG => τ z))
    (hτR : MapsTo τ iG R) (hτW : MapsTo τ iG W)
    (hval : ∀ j p, p ∈ source → f (c j p) = τ (aIu j p))
    (hpre : (S ∪ a '' T) ∩ f ⁻¹' (τ '' iG) =
      c false '' source ∪ c true '' source)
    (aKi : c false '' arm 0 = C) (b1p : c true '' arm 0 = a '' D)
    (cW : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) :
    Nonempty (af0 e R W S T C D f₀ f₁) := by
  let sources : Bool → Set P2 := fun j => if j then a '' T else S
  have hmaps : ∀ j, MapsTo (c j) source (sources j) := by
    intro j
    cases j
    · exact hc₀
    · exact hc₁
  have hpres := acpg (S := sources) c τ hdis hmaps hval hpre
  have eMh := acph (S := sources) c τ hdis hmaps
    (fun x hx y hy hxy => congrArg Subtype.val (hτi.injective
      (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) hxy)) hval hpre
  obtain ⟨d,hd,hdi,hdT,_,aSG,fYo,cy7⟩ :=
    acpi a (c true) (hc true).1 (hc true).2
      hc₁ beD (hpres true) b1p
  have fO : f '' S = f₀ '' S := image_congr a4Y
  have kJ : f '' (a '' T) = f₁ '' T := by
    rw [image_image]
    exact image_congr beD
  refine ⟨{
    first := c false
    second := d
    map := τ
    cVp := (hc false).1
    cVq := hd
    dgz := (hc false).2
    dgA := hdi
    ciU := hc₀
    cEi := hdT
    pl := hτ
    embedding := hτi
    cwC := hτR
    dX4 := hτW
    cwD := fun p hp => (a4Y (hc₀ hp)).symm.trans (hval false p hp)
    cEj := fun p hp => (aSG p hp).trans (hval true p hp)
    d0w := ?_
    d0x := fYo
    b3j := aKi
    ciV := cy7
    cVr := ?_
    cVs := ?_
    brS := cW }⟩
  · rw [←hpres false]
    ext x
    constructor
    · rintro ⟨hx,hxu⟩
      exact ⟨hx,show f x ∈ τ '' iG from (a4Y hx).symm ▸ hxu⟩
    · rintro ⟨hx,hxu⟩
      exact ⟨hx,show f₀ x ∈ τ '' iG from (a4Y hx) ▸ hxu⟩
  · intro z hz
    simpa only [sources,Bool.false_eq_true,if_false,fO] using eMh false z hz
  · intro z hz
    simpa only [sources,if_true,kJ] using eMh true z hz
end PoincareMT.aY.dO.Annuli
end
