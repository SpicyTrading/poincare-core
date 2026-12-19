/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Data.Fin.VecNotation
import PoincareCore.Part370
import PoincareCore.Part322
import PoincareCore.Part369
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => IsCompact
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => Diffeomorph
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => EuclideanSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
variable {n : ℕ} {M : Type u} [Qd M]
  [ChartedSpace (Qg ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
set_option maxHeartbeats 2400000 in
theorem sMY
    (g : RiemannianMetric n M)
    (regular : fDZ g)
    (equation : ∀ (p : M) (u : aW → E) (V : Fin 2 → aW → E)
      (center : aW) (radius : ℝ),
      aRJ g p 1 u V center radius → ContDiffAt ℝ ∞ u center →
      ∑ i : Fin 2, aco
        (aaZ (g.c7 (extChartAt (𝓡 n) p).symm)) u
        (fun y => fderiv ℝ u y (b i)) (b i) center = 0)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (ajC : Tendsto (fun j => aOV g (f j)) atTop
      (𝓝 (sInf (aGY g ''
        {h | ContMDiff (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}))))
    (aFo : ¬ ∃ B : ℝ, ∀ j p, 2 * aPv g (f j) p ≤ B) :
    Nonempty (jho g f) := by
  obtain ⟨d, e, he, hei, yA⟩ := fEa (n := n) (M := M)
  obtain ⟨k0, center, scale, hk0, hs, jg, hv, hq, hzero, zQ, bED⟩ :=
    sMZ g f hf aFo
  let v := fun j z => f (k0 j) ((chartAt aW (center j)).symm (scale j • z))
  obtain ⟨v0, k1, hv0, hk1, hlim, ae5, hderiv⟩ :=
    nUn g e he hei yA (alpha ∘ k0) (f ∘ k0)
      (fun j => hf (k0 j)) (ha.comp hk0.tendsto_atTop) (fun j => har (k0 j))
      (fun j => heq (k0 j)) center scale hs zQ
  have aaj (a : aW) := nTE g e he yA
    (alpha ∘ k0 ∘ k1) (f ∘ k0 ∘ k1) (fun j => hf (k0 (k1 j)))
    (ha.comp (hk0.comp hk1).tendsto_atTop) (fun j => har (k0 (k1 j)))
    (fun j => heq (k0 (k1 j))) (center ∘ k1) (scale ∘ k1) (fun j => hs (k1 j))
    (jg.comp hk1.tendsto_atTop) v0 hv0 hlim ae5 hderiv
    (fun j z => zQ (k1 j) z) (fun j z => hq (k1 j) z) a
  obtain ⟨hvs, hvh⟩ := nTI g regular equation e v0 aaj
  have eIu : Tendsto (fun j => ∫ z, agl g (v (k1 j)) z) atTop
      (𝓝 (sInf (aGY g ''
        {h | ContMDiff (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}))) := by
    simpa only [v, fun j => (bED (k1 j)).2, Function.comp_def] using
      ajC.comp (hk0.comp hk1).tendsto_atTop
  obtain ⟨hfinite, hbound⟩ := nTK g e (he.of_le (by simp)) hei yA
    (fun j => v (k1 j)) v0 (fun j => (hv (k1 j)).of_le (by simp)) hv0
    ae5 hderiv (fun j => (bED (k1 j)).1) eIu
  have ht0 := (kLs g e (he.of_le (by simp)) hei yA
    (fun j => v (k1 j)) v0 (fun j => (hv (k1 j)).of_le (by simp)) hv0 0
    (ae5.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0))
    (hderiv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0))).2
  have nUo : agl g v0 0 = 1 / 2 := tendsto_nhds_unique ht0 (by
    simpa only [v, fun j => hzero (k1 j)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2))))
  have g86 : ∃ x y : aW, v0 x ≠ v0 y := by
    by_contra! h
    have hc : (v0 : aW → M) = fun _ => v0 0 := funext fun x => h x 0
    have hz : agl g v0 0 = 0 := by
      rw [hc]
      simp [agl, xZ, mfderiv_const, Matrix.trace]
    linarith
  obtain ⟨sphere, hsmooth, apA, ai3, sM0⟩ :=
    sK9 g v0 hvs hvh hfinite
  refine ⟨⟨d, e, he, hei, yA, sphere, hsmooth, ?_, ai3, ?_, ?_⟩⟩
  · obtain ⟨x, y, hxy⟩ := g86
    refine ⟨aeJ x, aeJ y, ?_⟩
    rw [show sphere (aeJ x) = v0 x from congrFun apA x,
      show sphere (aeJ y) = v0 y from congrFun apA y]
    exact hxy
  · rw [sM0]
    exact hbound
  · right
    refine ⟨k0 ∘ k1, center ∘ k1, scale ∘ k1, hk0.comp hk1,
      (fun j => (hs (k1 j)).1), jg.comp hk1.tendsto_atTop, ?_, ?_, ?_⟩
    · simpa only [apA, Function.comp_def] using ae5
    · simpa only [apA, Function.comp_def] using hderiv
    · intro R _
      have h := (sK2 g e (he.of_le (by simp)) hei yA
        (fun j => v (k1 j)) v0 (fun j => (hv (k1 j)).of_le (by simp)) hv0
        ae5 hderiv (fun j z => zQ (k1 j) z) 0 R).1
      simpa only [a3S, apA, v, Function.comp_def] using h
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qd M]
  [ChartedSpace (Qg ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SecondCountableTopology M]
theorem nTj (g : RiemannianMetric n M)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (ha : Tendsto alpha atTop (𝓝 1)) (ha1 : ∀ j, 1 ≤ alpha j)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hmin : ∀ j (h : aZ → M), ContMDiff (𝓡 2) (𝓡 n) ∞ h →
      ¬ aFp h →
      aMi g (alpha j) (f j) ≤ aMi g (alpha j) h) :
    let I := sInf (aGY g ''
      {h | ContMDiff (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h})
    Tendsto (fun j => (aMi g (alpha j) (f j) - 4 * Real.pi) / 2)
      atTop (𝓝 I) ∧
      Tendsto (fun j => aOV g (f j)) atTop (𝓝 I) ∧
      Tendsto (fun j => aGY g (f j)) atTop (𝓝 I) := by
  let S : Set (aZ → M) :=
    {h | ContMDiff (𝓡 2) (𝓡 n) 1 h ∧ ¬ aFp h}
  let I := sInf (aGY g '' S)
  have hI : I = sInf (aOV g ''
      {h | ContMDiff (𝓡 2) (𝓡 n) ∞ h ∧ ¬ aFp h}) :=
    sKI g
  have ht := sKJ g alpha f ha ha1 hf hn hmin
  dsimp only at ht
  rw [← hI] at ht
  refine ⟨ht.1, ht.2, ?_⟩
  have hb : BddBelow (aGY g '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, -, rfl⟩
    exact g8J g h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht.2
  · intro j
    exact csInf_le hb ⟨f j, ⟨(hf j).of_le (by simp), hn j⟩, rfl⟩
  · intro j
    exact kKZ g (f j)
      (eIi g (f j) ((hf j).of_le (by simp)))
namespace q6
end q6
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qg Real (Fin 2)
private abbrev E3 := Qg Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zQK
    {ι : Type*} [Finite ι] (A B R : ι → Set E3) (W : Set E3) (height : E3 → Real)
    (hRB : ∀ i, R i ⊆ B i)
    (mvX : ∀ i, ∃ (K U : Set E3), Qb K ∧ IsOpen U ∧ R i ⊆ U ∧
      ∃ G : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x ∉ K, G x = x) ∧ (∀ x, height (G x) = height x) ∧ EqOn G id W ∧
        (∀ j, j ≠ i → EqOn G id (A j) ∧ EqOn G id (B j)) ∧
        (G '' A i) ∩ U = B i ∩ U) :
    ∃ K : Set E3, Qb K ∧
      ∃ H : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x ∉ K, H x = x) ∧ (∀ x, height (H x) = height x) ∧ EqOn H id W ∧
        ∀ i, ∃ U : Set E3, IsOpen U ∧ R i ⊆ U ∧ (H '' A i) ∩ U = B i ∩ U := by
  classical
  let := Fintype.ofFinite ι
  have hfinite (s : Finset ι) :
      ∃ K : Set E3, Qb K ∧
        ∃ H : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ x ∉ K, H x = x) ∧ (∀ x, height (H x) = height x) ∧ EqOn H id W ∧
          (∀ i, i ∉ s → EqOn H id (A i)) ∧
          ∀ i ∈ s, ∃ U : Set E3, IsOpen U ∧ R i ⊆ U ∧
            (H '' A i) ∩ U = B i ∩ U := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨∅, isCompact_empty, Diffeomorph.refl _ _ _,
        fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, by simp⟩
    | @insert i s his ih =>
      obtain ⟨K, hK, H, hfix, ju, hW, hsource, dm3⟩ := ih
      obtain ⟨L, V, hL, hV, hRV, G, atp, bgb, hGW, abZ, zQL⟩ := mvX i
      have hHA : H '' A i = A i := by rw [image_congr (hsource i his), image_id]
      refine ⟨K ∪ L, hK.union hL, H.trans G, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        change G (H x) = x
        rw [hfix x (fun h => hx (Or.inl h)), atp x (fun h => hx (Or.inr h))]
      · intro x
        exact (bgb (H x)).trans (ju x)
      · intro x hx
        change G (H x) = x
        rw [hW hx, id_eq, hGW hx]
        rfl
      · intro j hj x hx
        have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i s)
        change G (H x) = x
        rw [hsource j hjs hx, id_eq, (abZ j hji).1 hx]
        rfl
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjs
        · subst j
          refine ⟨V, hV, hRV, ?_⟩
          change (G ∘ H) '' A i ∩ V = _
          rw [image_comp, hHA]
          exact zQL
        · have hji : j ≠ i := fun h => his (h ▸ hjs)
          obtain ⟨U, hU, hRU, heq⟩ := dm3 j hjs
          have hGB : G '' B j = B j := by rw [image_congr (abZ j hji).2, image_id]
          refine ⟨G '' U, G.toHomeomorph.isOpenMap _ hU, ?_, ?_⟩
          · intro x hx
            exact ⟨x, hRU hx, (abZ j hji).2 (hRB j hx)⟩
          · change (G ∘ H) '' A j ∩ G '' U = _
            rw [image_comp, ← image_inter (f := (G : E3 → E3)) G.injective,
              heq, image_inter (f := (G : E3 → E3)) G.injective, hGB]
  obtain ⟨K, hK, H, hfix, ju, hW, _, dm3⟩ := hfinite Finset.univ
  exact ⟨K, hK, H, hfix, ju, hW, fun i => dm3 i (Finset.mem_univ i)⟩
open ahp
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qa E2 S2}
theorem zQM
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qe (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qe (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∃ S : Set E3, Qb S ∧
      ∃ G : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧
        (∀ z, inner Real (M.v : E3) (G z) = inner Real (M.v : E3) z) ∧
        EqOn G id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        (∀ D ∈ data.ends.caps, EqOn (G ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
        ∀ i, ∃ U : Set E3, IsOpen U ∧
          (fun y => data.toalJ.aa7 (data.am9 i y)) ''
            sphere (0 : E2) 1 ⊆ U ∧
          (G '' (data.toalJ.flatten.symm ''
            (H '' data.toalJ.C i))) ∩ U =
            (data.toalJ.flatten.symm ''
              data.toalJ.awq i) ∩ U := by
  let W := (data.toalJ.flatten ⁻¹' data.toalJ.aqh) ∪
    ⋃ D : {D // D ∈ data.ends.caps}, g '' (D.1.chart '' closedBall (0 : E2) 1)
  have hRB (i : Fin 3) :
      (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1 ⊆ data.toalJ.flatten.symm ''
          data.toalJ.awq i := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨data.toalJ.flatten
      (data.toalJ.aa7 (data.am9 i y)), ?_,
      data.toalJ.flatten.symm_apply_apply _⟩
    have hh : data.toalJ.flatten
        (data.toalJ.aa7 (data.am9 i y)) ∈
        data.toalJ.awq i ∩ data.toalJ.aqh := by
      rw [data.cUq i]
      exact mem_image_of_mem _ hy
    exact hh.1
  have mvX (i : Fin 3) := zQF
    data hg Φ χ H hH hχ apm ae0 i isOpen_univ (subset_univ _)
  obtain ⟨S, hS, G, hfix, ju, hW, hcap⟩ :=
    zQK
      (fun i => data.toalJ.flatten.symm ''
        (H '' data.toalJ.C i))
      (fun i => data.toalJ.flatten.symm '' data.toalJ.awq i)
      (fun i => (fun y => data.toalJ.aa7 (data.am9 i y)) ''
        sphere (0 : E2) 1) W (inner Real (M.v : E3)) hRB (fun i => by
        obtain ⟨S, U, hS, _, hU, _, hcU, _, G, hfix, ju, sW, lP, abZ, hcap, _⟩ := mvX i
        refine ⟨S, U, hS, hU, hcU, G, hfix, ju, ?_, abZ, hcap⟩
        intro z hz
        rcases hz with hz | hz
        · exact sW hz
        · obtain ⟨D, q, hq, rfl⟩ := mem_iUnion.mp hz
          exact lP D.1 D.2 hq)
  refine ⟨S, hS, G, hfix, ju, hW.mono subset_union_left, ?_, hcap⟩
  intro D hD q hq
  exact hW (Or.inr (mem_iUnion.mpr ⟨⟨D, hD⟩, mem_image_of_mem g hq⟩))
theorem zQN
    {ι : Type*} [Finite ι] {A B : ι → Set E3} {S T W R U : Set E3} (i : ι)
    (hA : ∀ j, Qb (A j)) (hB : ∀ j, Qb (B j))
    (hAd : Pairwise (fun j k => Disjoint (A j) (A k)))
    (hBd : Pairwise (fun j k => Disjoint (B j) (B k)))
    (hRA : R ⊆ A i) (hRB : R ⊆ B i)
    (hS : S = W ∪ ⋃ j, A j) (hT : T = W ∪ ⋃ j, B j)
    (hU : IsOpen U) (hRU : R ⊆ U) (hcap : A i ∩ U = B i ∩ U) :
    ∃ V : Set E3, IsOpen V ∧ R ⊆ V ∧
      A i ∩ V = B i ∩ V ∧ S ∩ V = T ∩ V := by
  let K : Set E3 := ⋃ j : {j : ι // j ≠ i}, A j ∪ B j
  have hK : IsClosed K := isClosed_iUnion_of_finite
    (fun j => (hA j).isClosed.union (hB j).isClosed)
  have hRK : Disjoint R K := by
    apply disjoint_left.mpr
    intro x hx hKx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hKx
    rcases hj with hj | hj
    · exact disjoint_left.mp (hAd j.property.symm) (hRA hx) hj
    · exact disjoint_left.mp (hBd j.property.symm) (hRB hx) hj
  have abZ (j : ι) (hji : j ≠ i) (x : E3) (hx : x ∉ K) : x ∉ A j ∧ x ∉ B j := by
    exact ⟨fun h => hx (mem_iUnion.mpr ⟨⟨j, hji⟩, Or.inl h⟩),
      fun h => hx (mem_iUnion.mpr ⟨⟨j, hji⟩, Or.inr h⟩)⟩
  refine ⟨U ∩ Kᶜ, hU.inter hK.isOpen_compl,
    fun x hx => ⟨hRU hx, fun h => disjoint_left.mp hRK hx h⟩, ?_, ?_⟩
  · rw [← inter_assoc, hcap, inter_assoc]
  · ext x
    constructor
    · rintro ⟨hx, hxV⟩
      refine ⟨?_, hxV⟩
      rcases hS ▸ hx with hxW | hxA
      · exact hT ▸ Or.inl hxW
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hxA
        by_cases hji : j = i
        · subst j
          exact hT ▸ Or.inr (mem_iUnion.mpr ⟨i, (hcap ▸
            (show x ∈ A i ∩ U from ⟨hj, hxV.1⟩)).1⟩)
        · exact False.elim ((abZ j hji x hxV.2).1 hj)
    · rintro ⟨hx, hxV⟩
      refine ⟨?_, hxV⟩
      rcases hT ▸ hx with hxW | hxB
      · exact hS ▸ Or.inl hxW
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hxB
        by_cases hji : j = i
        · subst j
          exact hS ▸ Or.inr (mem_iUnion.mpr ⟨i, (hcap.symm ▸
            (show x ∈ B i ∩ U from ⟨hj, hxV.1⟩)).1⟩)
        · exact False.elim ((abZ j hji x hxV.2).2 hj)
theorem zQO
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qe (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) (H : Qe (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∃ S : Set E3, Qb S ∧
      ∃ G : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ z ∉ S, G z = z) ∧
        (∀ z, inner Real (M.v : E3) (G z) = inner Real (M.v : E3) z) ∧
        EqOn G id (data.toalJ.flatten ⁻¹'
          data.toalJ.aqh) ∧
        (∀ D ∈ data.ends.caps, EqOn (G ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
        ∀ i, ∃ U : Set E3, IsOpen U ∧
          (fun y => data.toalJ.aa7 (data.am9 i y)) ''
            sphere (0 : E2) 1 ⊆ U ∧
          (G '' (data.toalJ.flatten.symm ''
            (H '' data.toalJ.C i))) ∩ U =
            (data.toalJ.flatten.symm ''
              data.toalJ.awq i) ∩ U ∧
          (G '' (data.toalJ.flatten.symm ''
            (H '' (data.toalJ.flatten '' range g)))) ∩ U =
            (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U := by
  obtain ⟨S, hS, G, hfix, ju, sW, lP, hcap⟩ :=
    zQM data hg Φ χ H hH hχ apm ae0
  let J := data.toalJ.flatten.symm
  let W := J '' data.toalJ.aqh
  have hGW : EqOn G id W := by
    rintro _ ⟨z, hz, rfl⟩
    apply sW
    change data.toalJ.flatten
      (data.toalJ.flatten.symm z) ∈ data.toalJ.aqh
    rwa [Diffeomorph.apply_symm_apply]
  have dWG : G '' W = W := by rw [image_congr hGW, image_id]
  have hcancel (X : Set E3) : J '' (data.toalJ.flatten '' X) = X := by
    rw [image_image]
    change (fun x => data.toalJ.flatten.symm
      (data.toalJ.flatten x)) '' X = X
    simp only [Diffeomorph.symm_apply_apply, image_id']
  refine ⟨S, hS, G, hfix, ju, sW, lP, ?_⟩
  intro i
  obtain ⟨U, hU, hcU, cv1⟩ := hcap i
  have lW (y : E2) (hy : y ∈ sphere (0 : E2) 1) :
      data.toalJ.flatten
        (data.toalJ.aa7 (data.am9 i y)) ∈
          data.toalJ.awq i ∩ data.toalJ.aqh := by
    rw [data.cUq i]
    exact mem_image_of_mem _ hy
  apply zQN i
    (A := fun j => G '' (J '' (H '' data.toalJ.C j)))
    (B := fun j => J '' data.toalJ.awq j) (W := W)
    (S := G '' (J '' (H '' (data.toalJ.flatten '' range g))))
    (T := data.toalJ.aa7 '' sphere (0 : E3) 1)
    (fun j => (((qyi data hg j).image H.continuous).image
      J.continuous).image G.continuous)
    (fun j => (qyj data j).image J.continuous)
    (fun j k hjk => disjoint_image_of_injective G.injective
      (disjoint_image_of_injective J.injective
        (disjoint_image_of_injective H.injective (data.dWm hjk))))
    (fun j k hjk => disjoint_image_of_injective J.injective (data.de4 hjk))
    ?_ ?_ ?_ ?_ hU hcU cv1
  · rintro _ ⟨y, hy, rfl⟩
    have hx : data.toalJ.flatten
        (data.toalJ.aa7 (data.am9 i y)) ∈
          H '' data.toalJ.C i :=
      ((iI3 data Φ χ H hH hχ apm ae0 i).symm ▸ lW y hy).1
    refine ⟨data.toalJ.aa7 (data.am9 i y),
      ⟨data.toalJ.flatten
        (data.toalJ.aa7 (data.am9 i y)), hx,
        data.toalJ.flatten.symm_apply_apply _⟩, ?_⟩
    exact sW (lW y hy).2
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨data.toalJ.flatten
      (data.toalJ.aa7 (data.am9 i y)),
      (lW y hy).1, data.toalJ.flatten.symm_apply_apply _⟩
  · rw [data.dGT, image_union, image_iUnion,
      eY1 data Φ χ H hH hχ apm, image_union, image_iUnion,
      image_union, image_iUnion, dWG]
  · rw [← hcancel (data.toalJ.aa7 '' sphere (0 : E3) 1),
      data.dGU, image_union, image_iUnion]
theorem zP7
    (data : ayn M P p e) (hg : g ∈ M.tree.leaves)
    (Φ : Real → Real → Qe (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hzero : ∀ z x, Φ 0 z x = x)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (χ : Real → Real) (fWz : ContDiff Real ∞ χ)
    (H : Qe (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ y, H y = ayP Φ (χ (y 2)) y)
    (hχ : ∀ z ∈ data.toalJ.I, χ z = 1)
    (apm : ∀ z ∈ data.toalJ.I,
      Φ 1 z '' data.toalJ.A z = data.toalJ.B z)
    (ae0 : ∀ i, ayP Φ 1 ''
      (data.toalJ.C i ∩ data.toalJ.aKX) =
        data.toalJ.awq i ∩ data.toalJ.aqh) :
    ∃ E : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, inner Real (M.v : E3) (E y) = inner Real (M.v : E3) y) ∧
      (∀ D ∈ data.ends.caps, EqOn (E ∘ g) g (D.chart '' closedBall (0 : E2) 1)) ∧
      (∀ i, ∃ U : Set E3, IsOpen U ∧
        (fun y => data.toalJ.aa7 (data.am9 i y)) ''
          sphere (0 : E2) 1 ⊆ U ∧
        ((E ∘ g) '' aQL data.ends (data.labels i)) ∩ U =
          (data.toalJ.flatten.symm ''
            data.toalJ.awq i) ∩ U ∧
        (E '' range g) ∩ U =
          (data.toalJ.aa7 '' sphere (0 : E3) 1) ∩ U) ∧
      ∃ K : Set E3, Qb K ∧
        ∃ F : Qe (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ y ∉ K, F y = y) ∧ EqOn F id data.toalJ.aqh ∧
          (∀ q : S2, F (H (data.toalJ.flatten (g q))) =
            data.toalJ.flatten (E (g q))) ∧
          ∀ i, F '' (H '' data.toalJ.C i) =
            (data.toalJ.flatten ∘ E ∘ g) ''
              aQL data.ends (data.labels i) := by
  let d := data.toalJ
  obtain ⟨τ, _, hτχ, L, hL, cow, zQP, _, K, hK, F₀, zQQ, zQR, hpoint, _⟩ :=
    zQp data hg Φ hzero hΦ hΦinv χ fWz H hH
  have hflat (y : E3) : d.flatten y 2 = inner Real (M.v : E3) y :=
    (data.bjF (data.D y)).trans (data.brz y)
  have mvT (y : E3) : inner Real (M.v : E3) (d.flatten.symm y) = y 2 := by
    rw [← hflat, d.flatten.apply_symm_apply]
  let Hτ := d.flatten.symm.trans (L.trans d.flatten)
  have hHτ (y : E3) : Hτ y = ayP Φ (τ (y 2)) y := by
    change d.flatten (L (d.flatten.symm y)) = _
    rw [hL, mvT, d.flatten.apply_symm_apply, d.flatten.apply_symm_apply]
  have hτ : ∀ z ∈ d.I, τ z = 1 := fun z hz => (hτχ hz).trans (hχ z hz)
  obtain ⟨S, hS, G, atp, bgb, dWG, cUC, btA⟩ :=
    zQO data hg Φ τ Hτ hHτ hτ apm ae0
  let E := L.trans G
  let F := F₀.trans (d.flatten.symm.trans (G.trans d.flatten))
  have hE (y : E3) : E y = G (L y) := rfl
  have hF (y : E3) : F y = d.flatten (G (d.flatten.symm (F₀ y))) := rfl
  have bkx (q : S2) : F (H (d.flatten (g q))) = d.flatten (E (g q)) := by
    rw [hF, hpoint, d.flatten.symm_apply_apply, hE]
  have zQS (i : Fin 3) :
      G '' (d.flatten.symm '' (Hτ '' d.C i)) =
        (E ∘ g) '' aQL data.ends (data.labels i) := by
    change G '' (d.flatten.symm '' (Hτ '' ((d.flatten ∘ g) '' _))) = _
    rw [image_image, image_image, image_image]
    apply image_congr
    intro q _
    change G (d.flatten.symm (d.flatten (L (d.flatten.symm (d.flatten (g q)))))) = G (L (g q))
    rw [d.flatten.symm_apply_apply, d.flatten.symm_apply_apply]
  have zQT : G '' (d.flatten.symm '' (Hτ '' (d.flatten '' range g))) =
      E '' range g := by
    rw [image_image, image_image, image_image]
    apply image_congr
    intro y _
    change G (d.flatten.symm (d.flatten (L (d.flatten.symm (d.flatten y))))) = G (L y)
    rw [d.flatten.symm_apply_apply, d.flatten.symm_apply_apply]
  refine ⟨E, fun y => (bgb (L y)).trans (cow y), ?_, ?_,
    K ∪ d.flatten '' S, hK.union (hS.image d.flatten.continuous), F, ?_, ?_, bkx, ?_⟩
  · intro D hD q hq
    change G (L (g q)) = g q
    have hh : L (g q) = g q := zQP D hD hq
    rw [hh]
    exact cUC D hD hq
  · intro i
    obtain ⟨U, hU, hcU, hcap, awY⟩ := btA i
    exact ⟨U, hU, hcU, by rwa [zQS i] at hcap,
      by rwa [zQT] at awY⟩
  · intro y hy
    rw [hF, zQQ y (fun hh => hy (Or.inl hh))]
    have hnot : d.flatten.symm y ∉ S := fun hh =>
      hy (Or.inr ⟨d.flatten.symm y, hh, d.flatten.apply_symm_apply y⟩)
    rw [atp _ hnot, d.flatten.apply_symm_apply]
  · intro y hy
    have zQU : y 2 ∈ d.I := by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy
      exact hyz.2.symm ▸ hz
    rw [hF, zQR zQU, id_eq]
    have zQV : d.flatten.symm y ∈ d.flatten ⁻¹' d.aqh := by
      change d.flatten (d.flatten.symm y) ∈ d.aqh
      rwa [d.flatten.apply_symm_apply]
    rw [dWG zQV, id_eq, d.flatten.apply_symm_apply]
  · intro i
    change F '' (H '' ((d.flatten ∘ g) '' _)) = _
    rw [image_image, image_image]
    exact image_congr (fun q _ => bkx q)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qg Real (Fin 2)
private abbrev E3 := Qg Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zzv
    {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun q => M.D (f q)) g)
    (hP : P.aIS ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ interior P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (hunique : ∀ q ∈ P.core, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y => inner Real (M.v : E3) (g y)) q = 0 → q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
      inner Real (M.v : E3) (g p) - x 0 ^ 2 + x 1 ^ 2) :
    (∃ d : alJ M P p e, Nat.card d.ends.aE1 = 1) ∨
    ∃ data : ayn M P p e,
      let d := data.toalJ
      ∃ (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
        (K : Set E2) (χ : Real → Real),
        (∀ z x, Φ 0 z x = x) ∧
        ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2) ∧
        ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2) ∧
        IsCompact K ∧ (∀ u z x, x ∉ K → Φ u z x = x) ∧
        ContDiff Real ∞ χ ∧ (∀ z ∈ d.I, χ z = 1) ∧
        (∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z) ∧
        (∀ i, ayP Φ 1 '' (d.C i ∩ d.aKX) =
          d.awq i ∩ d.aqh) ∧
        ∃ ρ > 0, ∃ U : Set E3, IsOpen U ∧ agC ρ ⊆ e.source ∧
          (∀ x ∈ agC ρ,
            (Real.sqrt d.scale)⁻¹ • x ∈ closedBall (0 : E2) d.aPi) ∧
          (d.flatten ∘ g ∘ e) '' agC ρ ⊆ U ∧
          ∀ u, EqOn (ayP Φ u) id U := by
  obtain ⟨d, hd⟩ := zzg
    M hg P hP adJ hp hc hunique e he0 hep he hei zF
  rcases hd with hone | ⟨Φ, K, χ, hzero, hΦ, hΦi, hK, hfix, hχ, awy,
    apm, ρ, hρ, U, hU, hsource, oq, amm, auI⟩
  · exact Or.inl ⟨d, hone⟩
  obtain ⟨d', iHv, _, jg, aao, hA, hB, hI, a⟩ :=
    zzw M hg P hP adJ
      (interior_subset hp) hc e he0 hep he hei zF d
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := a.zzx
  have j52 : ∀ z ∈ d'.I, Φ 1 z '' d'.A z = d'.B z := by
    intro z hz
    rw [hA, hB]
    exact apm z (hI hz)
  obtain ⟨E, aqD, data, z4, _, ae0⟩ :=
    zzy d' hg a b Φ hΦ hΦi j52
  refine Or.inr ⟨data, Φ, K, χ, hzero, hΦ, hΦi, hK, hfix, hχ, ?_, ?_,
    ae0, ρ, hρ, U, hU, hsource, ?_, ?_, auI⟩
  · rw [z4]
    change ∀ z ∈ d'.I, χ z = 1
    exact fun z hz => awy z (hI hz)
  · rw [z4]
    exact j52
  · rw [z4]
    change ∀ x ∈ agC ρ,
      (Real.sqrt d'.scale)⁻¹ • x ∈ closedBall (0 : E2) d'.aPi
    simpa only [jg, aao] using oq
  · rw [z4]
    change (d'.flatten ∘ g ∘ e) '' agC ρ ⊆ U
    simpa only [iHv] using amm
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Metric Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
open Classical in
set_option maxHeartbeats 800000 in
theorem j3.abzG
    {aJl X ι : Type*}
    [Qc aJl] [Qf ℝ aJl] [FiniteDimensional ℝ aJl]
    [DecidableEq aJl]
    [Qd X] [T2Space X]
    {e : ι → Qa X V3} {R K C F : Set X} {j : V2 → X}
    (he : j3 e K) (hK : Qb K) (hR : IsClosed R) (hKR : K ⊆ R)
    (beF : IsConnected R) (j6 : bKn R)
    (hC : IsClosed C) (bgj : IsConnected C) (hCR : C ⊆ R)
    (hBC : frontier R ⊆ C) (hF : Qb F) (hFR : F ⊆ R)
    (aHb : (Subtype.val : R → X) ⁻¹' C ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) = (Subtype.val : R → X) ⁻¹' F)
    (cW : frontier K = frontier R ∪ F)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C)
    (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (e4a : MapsTo j D (interior K)ᶜ) (hjR : MapsTo j D R)
    (hjC : Disjoint (j '' D) C)
    (kZ : ∀ z : D, j z ∈ F ↔ (z : V2) ∈ Q)
    (rim : C(Q, F)) (lW : ∀ u : Q, (rim u : X) = j u)
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1)
    (aEh : SimplicialComplex ℝ aJl) (duX : aEh.faces.Finite)
    (duY : ∀ s ∈ aEh.faces, s.card ≤ 3)
    {cjj : ℕ}
    (beH : Fin cjj ↪ aEh.lJ.pZ.ConnectedComponent)
    (gold : aJl → X)
    (bMI : e5 e gold aEh.space) (duZ : InjOn gold aEh.space)
    (Old : Fin cjj → Set X)
    (dZR : ∀ i, Old i = gold '' (aEh.abX (beH i)).space)
    (e34 : ∀ i, Qb (Old i)) (fw6 : ∀ i, IsConnected (Old i))
    (dhE : (⋃ i, Old i) = F)
    (fw7 : ∀ i, ∀ y ∈ Old i, _root_.connectedComponentIn F y = Old i)
    (fw8 : Pairwise fun i k => Disjoint (Old i) (Old k))
    (beG : Fin cjj → ℕ)
    (fw9 : ∀ i, Nat.card (aEh.abX (beH i)).vertices +
      Nat.card (Triangle
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) +
      2 * beG i = Nat.card (Edge
        (aEh.abX (beH i)).lJ.toPreAbstractSimplicialComplex) + 2) :
    ∃ M bHd : Set X,
      Qb M ∧ IsConnected M ∧ j3 e M ∧ C ⊆ M ∧ M ⊆ R ∧
      bHd.Nonempty ∧ Qb bHd ∧ bHd ⊆ interior R ∧
      Disjoint (frontier R) bHd ∧ frontier M = frontier R ∪ bHd ∧
      frontier ((Subtype.val : R → X) ⁻¹' M) = (Subtype.val : R → X) ⁻¹' bHd ∧
      ((Subtype.val : R → X) ⁻¹' C ⊆ interior ((Subtype.val : R → X) ⁻¹' M)) ∧
      (∀ (y : R) (p : Path y y),
        (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' bHd) →
        ∃ H : p.Homotopy (Path.refl y), ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ∧
      ∃ (Z : Set X) (s : Finset Z) (A : SimplicialComplex ℝ (s → ℝ × V3))
        (g : (s → ℝ × V3) → X)
        (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
        (S : Fin n → Set X) (aAI : Fin n → ℕ),
        A.faces.Finite ∧ (∀ t ∈ A.faces, t.card ≤ 3) ∧
        e5 e g A.space ∧ InjOn g A.space ∧
        (∀ i, S i = g '' (A.abX (pick i)).space) ∧
        (∀ i, Qb (S i)) ∧ (∀ i, IsConnected (S i)) ∧
        (⋃ i, S i) = bHd ∧
        (∀ i, ∀ y ∈ S i, _root_.connectedComponentIn bHd y = S i) ∧
        (Pairwise fun i k => Disjoint (S i) (S k)) ∧
        (∀ i, Nat.card (A.abX (pick i)).vertices +
          Nat.card (Triangle
            (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) +
          2 * aAI i = Nat.card (Edge
            (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
        (∀ i, aAI i = 0 → Nonempty (oG e (S i))) ∧
        Wall.bwV ((List.finRange n).map aAI) <
          Wall.bwV ((List.finRange cjj).map beG) := by
  classical
  obtain ⟨H, L, hH, hPH, lP, hLE, hL, hPL, P, anW, x, M,
    cQ, bwL, dZT, df0, bSu, heq, bRb, bjJ,
    hx, hM, hMc, bNd, cEZ, hCM, coV, hMR, hne, gbA, gbB, hdisj,
    a3u, e3P, dZN, iXA, iWg, aMH⟩ :=
    he.abzr hK hR hKR beF j6
      hC bgj hCR hBC hF hFR aHb hrel cW hloops
      hj hemb e4a hjR hjC kZ
  obtain ⟨_, _, j8⟩ :=
    Set.eiM hC hBC hFR aHb hrel cW
  have hlocal := he.abzS hPH
    (fun _ hz => lP (Or.inl hz)) hLE j8
  have hFK : F ⊆ K := fun _ hz => he.closed.frontier_subset (cW.symm ▸ Or.inr hz)
  have aor : F ∪ P.wR ⊆ K ∪ P.wR :=
    union_subset_union_left _ hFK
  have hne' : (anW ∩ _root_.connectedComponentIn (K ∪ P.wR) x).Nonempty := hM ▸ hne
  obtain ⟨_, _, s, phi, B, A, g, n, fxa, S, aAI, kept, select, pick,
    _, _, _, _, _, _, _, _, _, _, hB, hAB, hA, hg, hgi, hpure, _, _, _, _,
    himage, hunion, hdisjoint, aqt, hcount, aaW, _, _, _, aRe⟩ :=
    P.rfI hlocal inter_subset_right cQ
      (fun ε hpos hle => (aMH ε hpos hle).2.1) hloops hBC
      bwL dZT bRb bjJ heq x hne'
      bwL dZT aor rim lW anv aEh duX duY
      beH gold bMI duZ Old dZR e34 fw6
      dhE fw7 fw8 beG fw9
  have hAS : A.space ⊆ B.space := SimplicialComplex.zV hAB
  have hdim : ∀ t ∈ A.faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, hu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq hu
  refine ⟨M, anW ∩ M, hMc, bNd, cEZ, hCM, hMR, hne, gbA, gbB,
    hdisj, a3u, e3P, dZN, iWg, K ∪ P.wR, s, A,
    (fun z => (g z : X)), kept.length, pick, S ∘ select, aAI ∘ select,
    hA, hdim, hg.restrict_finite A hA hAS, hgi.mono hAS, himage,
    (fun i => (aqt i).1), (fun i => (aqt i).2.1), ?_, ?_,
    hdisjoint, hcount, aaW, aRe⟩
  · exact hM.symm ▸ hunion
  · intro i y hy
    exact hM.symm ▸ (aqt i).2.2.2.1 y hy
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {E X ι : Type*} [Qc E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qd X] {S : Set E}
  {e : ι → Qa X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
structure dI7 (D : anD (e := e) (R := R) old i)
    [Fintype D.complex.faces] {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3) where
  x : Fin (n + 3) → E
  y : Fin (n + 3) → E
  chart : ∀ j, arZ e f S R (x j) (y j)
  source : ∀ j, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ (p j)).space
    (chart j).chart.source
  affine : ∀ j, (D.complex.jZ (p j)).n9
    (fun z ↦ (chart j).chart (D.inverse z))
  mUw : ∀ j z, z ∈ (D.complex.jZ (p j)).space →
    (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
      (chart j).chart (D.inverse z) 0 = 0 ∧ (chart j).chart (D.inverse z) 1 = 0)
  mUx : ∀ j (k : Fin 2),
    ((D.complex.jZ (p j)).ayT
      {z | (D.inverse z : X) ∈ R ∧ (chart j).chart (D.inverse z) k.castSucc = 0}).space =
    (D.complex.jZ (p j)).space ∩
      {z | (D.inverse z : X) ∈ R ∧ (chart j).chart (D.inverse z) k.castSucc = 0}
  joint : ∀ j, oN ≃ₜ
    (D.complex.m6 {p j, p (finRotate (n + 3) j)}).space
  dIY : ∀ j, (joint j).f8
  left : Fin (n + 3) → anl
  right : Fin (n + 3) → anl
  map : ∀ j, ↥(oN ×ˢ Icc (0 : ℝ) 1) ≃ₜ
    (D.complex.m6 {p j}).space
  dIX : ∀ j, (map j).f8
  lower : ∀ j (z : oN),
    (map j ⟨(z, 0), z.property, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) =
      joint ((finRotate (n + 3)).symm j) ((left j).diamond z)
  upper : ∀ j (z : oN),
    (map j ⟨(z, 1), z.property, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) =
      joint j ((right j).diamond z)
  cwv : ∀ j k (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
    (z : P2 × ℝ).1 ∈ alP k ↔ (chart j).chart (D.inverse (map j z)) k.castSucc = 0
  axis : ∀ j (z : ↥(oN ×ˢ Icc (0 : ℝ) 1)),
    (z : P2 × ℝ).1 = (0, 0) ↔ (map j z : D.sample → ℝ × V3) ∈ D.axis.space
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def anl.eDl (a : anl) : Equiv.Perm (Fin 2) where
  toFun := a.index
  invFun := a.index
  left_inv := by
    intro j
    cases h : a.swap <;> simp [anl.index, aGw, h]
  right_inv := by
    intro j
    cases h : a.swap <;> simp [anl.index, aGw, h]
variable {X ι : Type*} [Qd X]
  {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem dI7.iS9
    (D : anD old i) [Fintype D.complex.faces]
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpv : range p = D.axis.vertices) (C : dI7 D p) :
    ∀ k, (D.complex.m6 {p k}).faces.Finite ∧
      (D.complex.m6 {p k}).space ⊆ D.complex.space ∧
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.m6 {p k}).space
        (C.chart k).chart.source := by
  intro k
  have hv : p k ∈ D.axis.vertices := hpv ▸ mem_range_self k
  have hs := D.cV5 (p k) hv
  exact ⟨D.complex.cwl _, hs.trans
    (zV (show D.complex.jZ (p k) ≤ D.complex from fun _ ht ↦ ht.1)),
    fun z hz ↦ C.source k (hs hz)⟩
theorem dI7.f9h
    (D : anD old i) [Fintype D.complex.faces]
    (lP : D.core ⊆ interior R)
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = D.axis.vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (C : dI7 D p) :
    ∃ (frame : Fin (n + 3) → anl) (closing : anl)
      (sigma : C3 → D.sample → ℝ × V3),
      frame 0 = anl.refl ∧
      closing = f9i (C.left 0) (C.right (Fin.last (n + 2)))
        (frame 0) (frame (Fin.last (n + 2))) ∧
      fF sigma (oN ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.ai9 D.axis).space ∧
      (∀ k : Fin (n + 3), fF sigma
        (oN ×ˢ Icc (k.val : ℝ) (k.val + 1))) ∧
      (∀ k, MapsTo sigma (oN ×ˢ Icc (k.val : ℝ) (k.val + 1))
        (D.complex.m6 {p k}).space) ∧
      (∀ k (x : ↥(oN ×ˢ Icc (k.val : ℝ) (k.val + 1))),
        sigma x = C.map k ⟨((frame k).linear (x : C3).1, (x : C3).2 - k.val),
          ((frame k).e2W _).mp x.property.1,
          by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩) ∧
      (∀ k j z, z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1) →
        ((C.chart k).chart (D.inverse (sigma z)) ((frame k).eDl j).castSucc = 0 ↔
          z.1 ∈ alP j)) ∧
      (∀ z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3),
        sigma z ∈ D.dZr.space ↔ z.1 ∈ alP 0 ∪ alP 1) ∧
      (∀ z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3),
        sigma z ∈ D.axis.space ↔ z.1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) = D.axis.space ∧
      ∀ x y : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            closing.linear (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            closing.linear (y : C3).1 = (x : C3).1) := by
  classical
  let t : Fin (n + 4) → ℝ := fun j ↦ j.val
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hsucc (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have aeH (j : Fin (n + 2)) : (finRotate (n + 3)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).mpr (hsucc j).symm
  have hlast : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  have fO : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr hlast.symm
  let B := fun j ↦ (D.complex.m6 {p j}).space
  let J := fun j : Fin (n + 2) ↦
    (D.complex.m6 {p j.castSucc, p (finRotate (n + 3) j.castSucc)}).space
  let bJ5 := (D.complex.m6
    {p (Fin.last (n + 2)), p (finRotate (n + 3) (Fin.last (n + 2)))}).space
  obtain ⟨kS, lZ, _, _, acH, _, _, hcover⟩ :=
    D.complex.gQ2 D.axis
      D.aKw D.f9j p hpi hpv hpf
  have hmaps (j : Fin (n + 3)) :
      ∃ map : ↥(oN ×ˢ Icc (t j.castSucc) (t j.succ)) ≃ₜ B j,
        map.f8 ∧ ∀ x,
          (map x : D.sample → ℝ × V3) = C.map j
            ⟨((x : C3).1, (x : C3).2 - (j.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨map, hm, hv⟩ :=
      kcu (C.map j) (C.dIX j) (j.val : ℝ)
    have hsource : oN ×ˢ Icc (j.val : ℝ) (j.val + 1) =
        oN ×ˢ Icc (t j.castSucc) (t j.succ) := by simp [t]
    let map' := (Homeomorph.setCongr hsource.symm).trans (map.trans (Homeomorph.setCongr rfl))
    refine ⟨map', hm.setCongr hsource rfl, ?_⟩
    intro x
    exact hv ⟨x, hsource.symm ▸ x.property⟩
  choose maps e0h b3a using hmaps
  have j4 (j : Fin (n + 2)) (x : oN) :
      (maps j.castSucc ⟨(x, t j.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc ((C.right j.castSucc).diamond x) := by
    rw [b3a]
    convert C.upper j.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have jG (j : Fin (n + 2)) (x : oN) :
      (maps j.succ ⟨(x, t j.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc ((C.left j.succ).diamond x) := by
    rw [b3a]
    have h := C.lower j.succ x
    rw [aeH] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have a1l (x : oN) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by
          change (0 : ℕ) < 1; omega)).le⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2)) ((C.left 0).diamond x) := by
    rw [b3a]
    have h := C.lower 0 x
    rw [fO] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_self] using h
  have hlast' (x : oN) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2))
          ((C.right (Fin.last (n + 2))).diamond x) := by
    rw [b3a]
    convert C.upper (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨frame, closing, sigma, hf0, hc, hPL, hval, himage, abD⟩ :=
    q5U t ht B J
      (fun j ↦ C.joint j.castSucc) (fun j ↦ C.dIY j.castSucc) maps e0h
      (fun j ↦ C.right j.castSucc) (fun j ↦ C.left j.succ)
      (C.left 0) (C.right (Fin.last (n + 2))) anl.refl
      (by intro j; simpa only [J, B, hsucc] using kS j)
      j4 jG bJ5 (C.joint (Fin.last (n + 2)))
      (by simpa only [bJ5, B, hlast] using lZ) a1l hlast' acH
  have htime : t 0 = 0 ∧ t (Fin.last (n + 3)) = (n : ℝ) + 3 := by
    simp [t]
  have aqP (x : ↥(oN ×ˢ Icc (0 : ℝ) (n + 3))) :
      ∃ j : Fin (n + 3), (x : C3).2 ∈ Icc (t j.castSucc) (t j.succ) := by
    apply ht.monotone.bpv
    simpa only [htime.1, htime.2] using x.property.2
  have e2X (k : Fin (n + 3))
      (x : ↥(oN ×ˢ Icc (k.val : ℝ) (k.val + 1))) :
      sigma x = C.map k ⟨((frame k).linear (x : C3).1, (x : C3).2 - k.val),
        ((frame k).e2W _).mp x.property.1,
        by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩ := by
    let y : ↥(oN ×ˢ Icc (t k.castSucc) (t k.succ)) :=
      ⟨x, by
        simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        exact x.property⟩
    exact (hval k y).trans (b3a k _)
  have dI8 (k : Fin (n + 3)) :
      MapsTo sigma (oN ×ˢ Icc (k.val : ℝ) (k.val + 1)) (B k) := by
    intro x hx
    rw [e2X k ⟨x, hx⟩]
    exact (C.map k _).property
  have cV6 (k : Fin (n + 3)) : fF sigma
      (oN ×ˢ Icc (k.val : ℝ) (k.val + 1)) := by
    have hm := (gUT
      (anl.iTa (C.dIY 0) (frame k))
      (ht Fin.castSucc_lt_succ)).trans (e0h k)
    obtain ⟨g, hg, ag6⟩ := hm
    have hh := hg.congr (fun x hx ↦
      (ag6 ⟨x, hx⟩).symm.trans (hval k ⟨x, hx⟩).symm)
    simpa [t] using hh
  have aae (k : Fin (n + 3)) (j : Fin 2) (z : C3)
      (hz : z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1)) :
      (C.chart k).chart (D.inverse (sigma z)) ((frame k).eDl j).castSucc = 0 ↔
        z.1 ∈ alP j := by
    rw [e2X k ⟨z, hz⟩, ← C.cwv]
    exact (frame k).q5V ⟨z.1, hz.1⟩ j
  have mJ (z : C3) (hz : z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3)) :
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0) := by
    obtain ⟨k, hk⟩ := aqP ⟨z, hz⟩
    have hz' : z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1) := by
      simpa [t] using (show z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) from
        ⟨hz.1, hk⟩)
    rw [e2X k ⟨z, hz'⟩, ← C.axis]
    exact (frame k).linear.map_eq_zero_iff
  have bgY : sigma '' (oN ×ˢ Icc (0 : ℝ) (n + 3)) =
      (D.complex.ai9 D.axis).space := by
    apply Eq.trans _ hcover
    simpa only [htime.1, htime.2] using himage
  have bQM : (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
      D.axis.space := by
    let : Fintype D.axis.faces := (D.aJU.subset D.aKw).fintype
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mJ _ ⟨axu 0 false
        (left_mem_segment ℝ _ _), ht⟩).mpr rfl
    · intro hz
      have hzN := D.complex.c4t D.aKw hz
      obtain ⟨x, hx, rfl⟩ := bgY.symm.subset hzN
      have hx0 := (mJ x hx).mp hz
      exact ⟨x.2, hx.2, congrArg sigma (Prod.ext hx0.symm rfl)⟩
  have aj9 (z : C3) (hz : z ∈ oN ×ˢ Icc (0 : ℝ) (n + 3)) :
      sigma z ∈ D.dZr.space ↔ z.1 ∈ alP 0 ∪ alP 1 := by
    obtain ⟨k, hk⟩ := aqP ⟨z, hz⟩
    have hz' : z ∈ oN ×ˢ Icc (k.val : ℝ) (k.val + 1) := by
      simpa [t] using (show z ∈ oN ×ˢ Icc (t k.castSucc) (t k.succ) from
        ⟨hz.1, hk⟩)
    have hv : p k ∈ D.axis.vertices := hpv ▸ mem_range_self k
    have ab8 := D.cV5 (p k) hv (dI8 k hz')
    have bKX := zV
      (show D.complex.jZ (p k) ≤ D.complex from fun _ ht ↦ ht.1) ab8
    rw [D.q9n _ bKX, (C.chart k).q9o _ (C.source k ab8)]
    have wD : (D.inverse (sigma z) : X) ∈ R :=
      interior_subset (lP (D.inverse (sigma z)).property)
    have h0 := aae k 0 z hz'
    have h1 := aae k 1 z hz'
    cases hs : (frame k).swap <;>
      simpa [anl.eDl, anl.index,
        aGw, hs, Fin.rev, wD, or_comm] using (or_congr h0 h1)
  refine ⟨frame, closing, sigma, hf0, hc, ?_, bgY, cV6, dI8,
    e2X, aae, aj9, mJ, bQM, ?_⟩
  · simpa only [htime.1, htime.2] using hPL
  · rw [htime.1, htime.2] at abD
    exact abD
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Cube" => closedBall (0 : V3) 1
theorem aaY6 {ι : Type*} [Finite ι]
    (S : ι → Set V4) (e : ∀ i, S i ≃ₜ frontier Cube)
    (he : ∀ i, (e i).f8) (hSS : ∀ i, S i ⊆ Sphere)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {U : Set Sphere} (hU : IsOpen U) (hUc : IsConnected U)
    (cW : frontier U = ⋃ i, (Subtype.val : Sphere → V4) ⁻¹' S i) :
    ∃ B : ι → Set V4,
      (∀ i, c8 V3 (B i) (S i) ∧ B i ⊆ Sphere ∧
        IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (B i \ S i))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (Subtype.val : Sphere → V4) '' U = Sphere \ ⋃ i, B i ∧
      (Subtype.val : Sphere → V4) '' closure U = Sphere \ ⋃ i, B i \ S i := by
  have aso (i : ι) : Disjoint U ((Subtype.val : Sphere → V4) ⁻¹' S i) := by
    apply disjoint_left.mpr
    intro x hx hxS
    have hf : x ∈ frontier U := cW.symm.subset (mem_iUnion.mpr ⟨i, hxS⟩)
    exact hf.2 (hU.interior_eq.symm ▸ hx)
  have aph (i : ι) : (Subtype.val : Sphere → V4) ⁻¹' S i ⊆ closure U :=
    (subset_iUnion (fun i => (Subtype.val : Sphere → V4) ⁻¹' S i) i).trans
      (cW.symm.subset.trans frontier_subset_closure)
  obtain ⟨B, hB, hBU, hBd, hcl⟩ :=
    aaY7 S e he hSS hdis hUc aso aph
  let W := Sphere \ ⋃ i, B i
  have hUW : (Subtype.val : Sphere → V4) '' U ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.property, ?_⟩
    intro hh
    obtain ⟨i, hi⟩ := mem_iUnion.mp hh
    exact disjoint_left.mp (hBU i) hi hx
  have bxy : W.Nonempty := (hUc.nonempty.image Subtype.val).mono hUW
  have exO : IsConnected W := aaX2 B S
    (fun i => (hB i).1) (fun i => (hB i).2.1) hBd (fun i => (hB i).2.2.1) bxy
  have eZa : IsPreconnected ((Subtype.val : Sphere → V4) ⁻¹' W) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (by
      simpa only [Subtype.range_coe] using (sdiff_subset : W ⊆ Sphere))]
    exact exO.isPreconnected
  have kO : Disjoint (frontier U) ((Subtype.val : Sphere → V4) ⁻¹' W) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cW.subset hx)
    exact hy.2 (mem_iUnion.mpr ⟨i, (hB i).1.1 hi⟩)
  have hWU : (Subtype.val : Sphere → V4) ⁻¹' W ⊆ U := by
    apply eZa.aTT hU kO
    obtain ⟨x, hx⟩ := hUc.nonempty
    exact ⟨x, hUW ⟨x, hx, rfl⟩, hx⟩
  have hUeq : (Subtype.val : Sphere → V4) '' U = W := by
    apply Subset.antisymm hUW
    intro x hx
    exact ⟨⟨x, hx.1⟩, hWU hx, rfl⟩
  refine ⟨B, fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.1⟩, hBd, hUeq, ?_⟩
  apply Subset.antisymm hcl
  intro x hx
  by_cases hxb : x ∈ ⋃ i, B i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hxb
    have hxS : x ∈ S i := by
      by_contra hn
      exact hx.2 (mem_iUnion.mpr ⟨i, hi, hn⟩)
    exact ⟨⟨x, hx.1⟩, aph i hxS, rfl⟩
  · exact ⟨⟨x, hx.1⟩, subset_closure (hWU ⟨hx.1, hxb⟩), rfl⟩
end Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Cube" => closedBall (0 : V3) 1
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem aaof
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {F : V3 × ℝ → X}
    (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I))
    {k q : Set V3} (hk : c8 P2 k q) (hkS : k ⊆ Sphere) :
    Nonempty (adW e (F '' (k ×ˢ I))
      (F '' ((q ×ˢ I) ∪ (k ×ˢ ({0, 1} : Set ℝ))))) := by
  exact bUI
    (hk.prod (aa2 (show (0 : ℝ) < 1 from zero_lt_one)))
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] V3)
    hF (prod_mono hkS subset_rfl) hFi
private theorem aaog
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {H bd W R : Set X}
    (hball : adW e H bd) (hHR : H ⊆ R) (nZ : W ∩ H ⊆ bd) :
    R ∩ (interior W)ᶜ = (R ∩ (interior (W ∪ H))ᶜ) ∪ H := by
  have hdis : Disjoint (interior W) (interior H) := by
    apply disjoint_left.mpr
    intro x hxW hxH
    have ag8 : x ∈ frontier H := hball.frontier_eq.symm ▸
      nZ ⟨interior_subset hxW, interior_subset hxH⟩
    exact ag8.2 hxH
  have kO : Disjoint (interior W) H := by
    rw [← hball.aJn]
    exact hdis.closure_right isOpen_interior
  have hlocal : interior (W ∪ H) ∩ Hᶜ ⊆ interior W := by
    apply interior_maximal _ (isOpen_interior.inter hball.isCompact.isClosed.isOpen_compl)
    intro x hx
    exact (interior_subset hx.1).resolve_right hx.2
  apply Subset.antisymm
  · intro x hx
    by_cases hxH : x ∈ H
    · exact Or.inr hxH
    · exact Or.inl ⟨hx.1, fun h => hx.2 (hlocal ⟨h, hxH⟩)⟩
  · rintro x (hx | hx)
    · exact ⟨hx.1, fun h => hx.2 (interior_mono subset_union_left h)⟩
    · exact ⟨hHR hx, fun h => disjoint_left.mp kO h hx⟩
theorem kb0
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R K B : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e B)
    (F : V3 × ℝ → X)
    (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = s.map z)
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (sW : P.map '' (Rim ×ˢ J) ⊆ B)
    {k q : Set V3} (hk : c8 P2 k q) (hkS : k ⊆ Sphere)
    (kS : (s.map '' k) ∩ (P.map '' (Rim ×ˢ J)) = s.map '' q)
    (b : Bool) (lW : s.map '' q = P.aw0 b) :
    let H := F '' (k ×ˢ I)
    let W := (F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR
    IsCompact H ∧
      H ∩ P.wR = F '' (q ×ˢ {(1 : ℝ)}) ∧
      Disjoint H P.acw ∧
      W ∪ H = K ∪ P.wR ∧
      W ∩ H = F '' (q ×ˢ I) := by
  classical
  let H := F '' (k ×ˢ I)
  let A := Sphere \ (k \ q)
  have hqS : q ⊆ Sphere := hk.1.trans hkS
  have gAX : H ⊆ K := by
    rw [← hFK]
    exact image_mono (prod_mono hkS subset_rfl)
  have iMi (t : Set V3) (ht : t ⊆ Sphere) :
      F '' (t ×ˢ {(1 : ℝ)}) = s.map '' t := by
    ext x
    constructor
    · rintro ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
      have hu1 : u = 1 := hu
      subst u
      exact ⟨z, hz, (htop z (ht hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z, 1), ⟨hz, rfl⟩, htop z (ht hz)⟩
  have fsJ : H ∩ P.wR = F '' (q ×ˢ {(1 : ℝ)}) := by
    rw [iMi q hqS]
    apply Subset.antisymm
    · rintro x ⟨⟨⟨z, t⟩, ⟨hzk, ht⟩, rfl⟩, biw⟩
      have aYU := a0V.subset ⟨biw, gAX ⟨(z, t), ⟨hzk, ht⟩, rfl⟩⟩
      let y := s.parametrization.symm ⟨F (z, t), sW aYU⟩
      have hy : s.map y = F (z, t) :=
        (s.map_eq y).trans (congrArg Subtype.val (s.parametrization.apply_symm_apply _))
      have heq : (z, t) = ((y : V3), 1) := hFi ⟨hkS hzk, ht⟩
        ⟨y.property, by norm_num⟩ (hy.symm.trans (htop y y.property).symm)
      have ht1 : t = 1 := congrArg Prod.snd heq
      subst t
      apply kS.subset
      exact ⟨⟨z, hzk, (htop z (hkS hzk)).symm⟩, aYU⟩
    · intro x hx
      have cv3 := kS.symm.subset hx
      have hxH : x ∈ H := by
        rw [← iMi q hqS] at hx
        exact image_mono (prod_mono hk.1 (by intro t ht; rcases ht with rfl; norm_num)) hx
      exact ⟨hxH, (a0V.symm.subset cv3.2).1⟩
  have aaoh : P.acw ⊆ P.wR := by
    exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have kO : Disjoint H P.acw := by
    apply disjoint_left.mpr
    intro x hxH bcT
    have aLw := fsJ.subset ⟨hxH, aaoh bcT⟩
    rw [iMi q hqS, lW] at aLw
    have arW : x ∈ P.agy := (P.cwi b).trans (by
      rw [P.aZb]
      cases b
      · exact subset_union_left
      · exact subset_union_right) aLw
    exact (P.b7A.symm ▸ arW).2 bcT
  have hAk : A ∪ k = Sphere := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · exact hkS hz
    · intro hz
      by_cases hzk : z ∈ k
      · exact Or.inr hzk
      · exact Or.inl ⟨hz, fun h => hzk h.1⟩
  have qMr : A ∩ k = q := by
    ext z
    constructor
    · intro hz
      by_contra hnot
      exact hz.1.2 ⟨hz.2, hnot⟩
    · exact fun hz => ⟨⟨hqS hz, fun h => h.2 hz⟩, hk.1 hz⟩
  have hWH : ((F '' (A ×ˢ I)) ∪ P.wR) ∪ H = K ∪ P.wR := by
    rw [union_right_comm, ← image_union, ← union_prod, hAk, hFK]
  have hAH : (F '' (A ×ˢ I)) ∩ H = F '' (q ×ˢ I) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z, hz, hzx⟩, ⟨w, hw, hwx⟩⟩
      have hzw : z = w := hFi ⟨hz.1.1, hz.2⟩ ⟨hkS hw.1, hw.2⟩ (hzx.trans hwx.symm)
      subst w
      exact ⟨z, ⟨qMr.subset ⟨hz.1, hw.1⟩, hz.2⟩, hzx⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hza := qMr.symm.subset hz.1
      exact ⟨⟨z, ⟨hza.1, hz.2⟩, rfl⟩, ⟨z, ⟨hza.2, hz.2⟩, rfl⟩⟩
  refine ⟨(hk.isCompact.prod isCompact_Icc).image_of_continuousOn
    (hF.continuousOn.mono (prod_mono hkS subset_rfl)), fsJ, kO, hWH, ?_⟩
  rw [union_inter_distrib_right, hAH, inter_comm P.wR H, fsJ]
  apply union_eq_left.mpr
  exact image_mono (prod_mono subset_rfl (by intro t ht; rcases ht with rfl; norm_num))
theorem mDi
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R K B : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e B)
    (F : V3 × ℝ → X)
    (hF : e5 e F (Sphere ×ˢ I))
    (hFi : InjOn F (Sphere ×ˢ I)) (hFK : F '' (Sphere ×ˢ I) = K)
    (htop : ∀ z ∈ Sphere, F (z, 1) = s.map z)
    (a0V : P.wR ∩ K = P.map '' (Rim ×ˢ J))
    (sW : P.map '' (Rim ×ˢ J) ⊆ B)
    {k q : Set V3} (hk : c8 P2 k q) (hkS : k ⊆ Sphere)
    (kS : (s.map '' k) ∩ (P.map '' (Rim ×ˢ J)) = s.map '' q)
    (b : Bool) (lW : s.map '' q = P.aw0 b)
    (ambient : Set X) (dza : K ⊆ ambient) :
    let H := F '' (k ×ˢ I)
    let W := (F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR
    Nonempty (adW e H (F '' ((q ×ˢ I) ∪ (k ×ˢ ({0, 1} : Set ℝ))))) ∧
      Disjoint H (interior W) ∧
      ambient ∩ (interior W)ᶜ =
        (ambient ∩ (interior (K ∪ P.wR))ᶜ) ∪ H := by
  obtain ⟨hball⟩ := aaof hF hFi hk hkS
  obtain ⟨_, _, _, hunion, nZ⟩ := P.kb0
    s F hF hFi hFK htop a0V sW hk hkS kS b lW
  have gAX : F '' (k ×ˢ I) ⊆ ambient :=
    (image_mono (prod_mono hkS subset_rfl)).trans (hFK.subset.trans dza)
  have bcj : ((F '' ((Sphere \ (k \ q)) ×ˢ I)) ∪ P.wR) ∩
      (F '' (k ×ˢ I)) ⊆ F '' ((q ×ˢ I) ∪ (k ×ˢ ({0, 1} : Set ℝ))) := by
    rw [nZ]
    exact image_mono subset_union_left
  have heq := aaog hball gAX bcj
  rw [hunion] at heq
  refine ⟨⟨hball⟩, ?_, heq⟩
  apply disjoint_left.mpr
  intro x hxH hxW
  have hx := heq.symm.subset (Or.inr hxH)
  exact hx.2 hxW
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem aame
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qa X V3} {R K S B V : Set X} {k : V2 → X}
    (hR : Qb R) (he : j3 e R) (hK : Qb K) (aRw : j3 e K)
    (hKR : K ⊆ interior R) (sB : oG e B)
    (hBS : Disjoint B S) (cW : frontier K = B ∪ S)
    (kS : K ∩ (k '' Disk) = k '' Rim)
    (hk : e5 e k Disk)
    (cLy : Topology.IsEmbedding (fun z : Disk => k z))
    (hkR : MapsTo k Disk (interior R))
    (hkS : ∀ z ∈ Disk, k z ∈ S ↔ z ∈ Rim)
    (hV : IsOpen V) (hkV : k '' Disk ⊆ V) :
    ∃ P : uY e (R ∩ (interior K)ᶜ) k,
      MapsTo P.map (Disk ×ˢ I) (V ∩ interior R ∩ Bᶜ) ∧
      (∀ z ∈ Disk ×ˢ I, P.map z ∈ S ↔ z.1 ∈ Rim) ∧
      IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹' P.acw) ∧
      Qb P.vY ∧ j3 e P.vY ∧
      P.wR ∩ K = P.map '' (Rim ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      Qb (K ∪ P.wR) ∧ j3 e (K ∪ P.wR) ∧
      frontier (K ∪ P.wR) = (frontier K \ P.acw) ∪ P.agy ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        IsOpen ((Subtype.val : (R ∩ (interior K)ᶜ : Set X) → X) ⁻¹'
          (P.map '' (Disk ×ˢ Ioo (-η) η))) ∧
        IsOpen ((Subtype.val : S → X) ⁻¹'
          (P.map '' (Rim ×ˢ Ioo (-η) η))) := by
  obtain ⟨hL,ccQ,_,nZ,brD⟩ := he.ds0 hR aRw hKR
  have hkK (z : V2) (hz : z ∈ Disk) : k z ∉ interior K := by
    intro hzK
    obtain ⟨w,hw,heq⟩ := kS.subset ⟨interior_subset hzK,⟨z,hz,rfl⟩⟩
    have hzS : k z ∈ S := heq ▸ (hkS w (sphere_subset_closedBall hw)).mpr hw
    exact (cW.symm.subset (Or.inr hzS)).2 hzK
  have hkB : Disjoint (k '' Disk) B := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hxB
    have hxK := aRw.closed.frontier_subset (cW.symm.subset (Or.inl hxB))
    obtain ⟨w,hw,heq⟩ := kS.subset ⟨hxK,⟨z,hz,rfl⟩⟩
    exact disjoint_left.mp hBS hxB (heq ▸ (hkS w (sphere_subset_closedBall hw)).mpr hw)
  have hkL : MapsTo k Disk (R ∩ (interior K)ᶜ) := fun z hz => ⟨interior_subset (hkR hz),hkK z hz⟩
  have aRx (z : Disk) : k z ∈ frontier (R ∩ (interior K)ᶜ) ↔ (z : V2) ∈ Rim := by
    rw [brD,cW]
    constructor
    · rintro ((hzB | hzS) | hzR)
      · exact False.elim (disjoint_left.mp hkB ⟨z,z.property,rfl⟩ hzB)
      · exact (hkS z z.property).mp hzS
      · exact False.elim (hzR.2 (hkR z.property))
    · intro hz
      exact Or.inl (Or.inr ((hkS z z.property).mpr hz))
  have iye : IsOpen (V ∩ interior R ∩ Bᶜ) :=
    (hV.inter isOpen_interior).inter sB.isCompact.isClosed.isOpen_compl
  have mDo : k '' Disk ⊆ V ∩ interior R ∩ Bᶜ := by
    intro x hx
    exact ⟨⟨hkV hx,by obtain ⟨z,hz,rfl⟩ := hx; exact hkR hz⟩,
      fun hxB => disjoint_left.mp hkB hx hxB⟩
  obtain ⟨P,ck9,hopen,b25,j8,hint,bUH,adq,_,_,aMH⟩ :=
    iL9 hL ccQ hk cLy hkL aRx iye mDo
  have hmark (z : V2 × ℝ) (hz : z ∈ Disk ×ˢ I) : P.map z ∈ S ↔ z.1 ∈ Rim := by
    rw [←P.proper z hz,brD,cW]
    exact ⟨fun h => Or.inl (Or.inr h),fun h => h.elim
      (fun h => h.elim (fun hb => False.elim ((ck9 hz).2 hb)) id)
      (fun hr => False.elim (hr.2 (ck9 hz).1.2))⟩
  have aa9 : P.wR ∩ K = P.map '' (Rim ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hzK⟩
      have aP5 : z ∈ Disk ×ˢ I := ⟨hz.1,by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      have avH : P.map z ∈ frontier K := nZ.subset ⟨P.inside aP5,hzK⟩
      exact ⟨z,⟨(P.proper z aP5).mp (brD.symm.subset (Or.inl avH)),hz.2⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have aP5 : z ∈ Disk ×ˢ I := ⟨sphere_subset_closedBall hz.1,
        by constructor <;> linarith [hz.2.1,hz.2.2]⟩
      exact ⟨⟨z,⟨sphere_subset_closedBall hz.1,hz.2⟩,rfl⟩,
        aRw.closed.frontier_subset (cW.symm.subset (Or.inr ((hmark z aP5).mpr hz.1)))⟩
  have bBl : frontier R ∩ (interior K)ᶜ = frontier R := by
    apply inter_eq_left.mpr
    intro x hx hxK
    exact hx.2 (hKR (interior_subset hxK))
  have mDm : frontier (R ∩ (interior K)ᶜ) = frontier K ∪ (frontier R ∩ (interior K)ᶜ) := by
    rwa [bBl]
  have c4q : P.wR ⊆ interior R := by
    rintro x ⟨z,hz,rfl⟩
    exact (ck9 ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩).1.2
  obtain ⟨bjI,hDc,_,_,bbm,_⟩ := P.mDn
    aRw hK hKR rfl mDm c4q b25 hint bUH adq aMH
  refine ⟨P,ck9,hmark,hopen,j8,b25,aa9,hDc,bjI,bbm,?_⟩
  intro η hη hη1
  refine ⟨(aMH η hη hη1).1,?_⟩
  have b24 : S ⊆ frontier (R ∩ (interior K)ᶜ) := fun x hx =>
    brD.symm.subset (Or.inl (cW.symm.subset (Or.inr hx)))
  exact ((aMH η hη hη1).2).preimage (continuous_inclusion b24)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
theorem aan8
    {X E ι : Type*} [Qd X] [T2Space X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (j : E → X)
    (hj : e5 e j d) (hji : InjOn j d) :
    ∃ (H : Disk ≃ₜ d) (k : V2 → X), H.f8 ∧
      e5 e k Disk ∧
      Topology.IsEmbedding (fun z : Disk => k z) ∧
      (∀ z : Disk, k z = j (H z)) ∧
      (∀ z : Disk, (z : V2) ∈ Rim ↔ (H z : E) ∈ q) ∧
      k '' Disk = j '' d ∧ k '' Rim = j '' q := by
  obtain ⟨H0,hH0,hHq⟩ := hd.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  let H := H0.symm
  have hH : H.f8 := hH0.symm
  obtain ⟨u,hu,hHu⟩ := hH
  let k := j ∘ u
  have huD : MapsTo u Disk d := fun z hz => (hHu ⟨z,hz⟩) ▸ (H ⟨z,hz⟩).property
  have aCY (z : Disk) : k z = j (H z) := congrArg j (hHu z).symm
  have brK (z : Disk) : (z : V2) ∈ Rim ↔ (H z : E) ∈ q := by
    have hh := hHq (H z)
    rw [H0.apply_symm_apply,frontier_closedBall _ one_ne_zero] at hh
    exact hh.symm
  have bhZ : e5 e k Disk := by
    have mDp := hu
    obtain ⟨J,hJ,hJs,_⟩ := mDp
    exact hJs ▸ hj.afH J hJ (hJs.symm ▸ hu)
      (fun z hz => huD (hJs.subset hz))
  let : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cLy : Topology.IsEmbedding (fun z : Disk => k z) := by
    apply (bhZ.continuousOn.domRestrict.isClosedEmbedding ?_).isEmbedding
    intro z w hzw
    have hh := hji (H z).property (H w).property ((aCY z).symm.trans (hzw.trans (aCY w)))
    exact H.injective (Subtype.ext hh)
  refine ⟨H,k,⟨u,hu,hHu⟩,bhZ,cLy,aCY,brK,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨H ⟨z,hz⟩,(H ⟨z,hz⟩).property,(aCY ⟨z,hz⟩).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨H.symm ⟨z,hz⟩,(H.symm ⟨z,hz⟩).property,?_⟩
      rw [aCY,H.apply_symm_apply]
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨H ⟨z,sphere_subset_closedBall hz⟩,(brK _).mp hz,(aCY _).symm⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨H.symm ⟨z,hd.1 hz⟩,(brK _).mpr ?_,?_⟩
      · simpa only [H.apply_symm_apply] using hz
      · rw [aCY,H.apply_symm_apply]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => (P2 × ℝ)
local notation "J" => Icc (-1 : ℝ) 1
local notation "Square" => (J ×ˢ J : Set P2)
local notation "Cube" => (Square ×ˢ J : Set P3)
theorem iPx (z : Cube) :
    (z : P3) ∈ frontier Cube ↔
      (|z.val.1.1| = 1 ∨ |z.val.1.2| = 1) ∨ |z.val.2| = 1 := by
  rw [frontier_prod_eq, frontier_prod_eq]
  simp only [closure_prod_eq, isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1), mem_union, mem_prod,
    mem_insert_iff, mem_singleton_iff, z.property.1.1, z.property.1.2,
    z.property.2, true_and, and_true,
    abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  tauto
theorem aiV.aaB3
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L))
    (hdim : Fintype.card ι + Fintype.card κ = 3) (hi : Fintype.card ι = 2) :
    ∃ (p : P3 → lY ι κ L) (G : Cube ≃ₜ D),
      e5 e p Cube ∧
      (∀ z : Cube, p z = (G z : lY ι κ L)) ∧
      InjOn p Cube ∧ p '' Cube = D ∧
      (∀ z ∈ Cube, p z ∈ aCn ι κ L (3 / 2) ↔
        |z.1.1| = 1 ∨ |z.1.2| = 1) ∧
      (∀ z ∈ Cube, p z ∈ frontier D ↔ z ∈ frontier Cube) ∧
      (∀ i : Bool, ∀ z ∈ Cube,
        p z ∈ p '' (Square ×ˢ {if i then (1 : ℝ) else -1}) ↔
          z.2 = if i then 1 else -1) ∧
      Disjoint (p '' (Square ×ˢ {(1 : ℝ)})) (p '' (Square ×ˢ {(-1 : ℝ)})) ∧
      ((p '' (Square ×ˢ {(1 : ℝ)})) ∪ (p '' (Square ×ˢ {(-1 : ℝ)}))) ∪
        aCn ι κ L (3 / 2) = frontier D := by
  classical
  obtain ⟨s, F, K, A, H, g, J0, B, ann, hFc, hF, hfi, hK, hA, hKs, hA0, hA1, hA2,
      hH, hgc, hg, abw, hball, _, kfA, mLi, _, _, hJs, a5X,
      _, _, _, _, aT9, _, _⟩ := b.aaNR he hdim hi
  have hmark : D ∩ frontier (p7 ι κ L) =
      aCn ι κ L (3 / 2) := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hm⟩
    · omega
    · exact hm
  have ft6 : aCn ι κ L (3 / 2) ⊆ p7 ι κ L := by
    rw [← hmark]
    exact inter_subset_left.trans b.a0c
  have mLo : aCn ι κ L (3 / 2) ⊆ frontier D := by
    rw [← hmark]
    intro x hx
    exact ((b.ball.ftK b.a0c).symm.subset hx).1
  obtain ⟨d, r, Q, hQ, hd, _, _, ayS, rP, fq⟩ :=
    aaMM hball ann aT9 (SimplicialComplex.zV mLi)
  obtain ⟨q, hq, abR⟩ := hQ
  have hqA (z : P3) (hz : z ∈ Cube) : q z ∈ (A 1).space := by
    rw [← abR ⟨z, hz⟩]
    exact (Q ⟨z, hz⟩).property
  have hqK : MapsTo q Cube K.space := fun z hz =>
    SimplicialComplex.zV (hA 1).1 (hqA z hz)
  let p : P3 → lY ι κ L := fun z => g (q z)
  have bG1 : e5 e p Cube := by
    obtain ⟨T, hT, hTs, q7⟩ := hq
    rw [← hTs]
    exact abw.afH T hT ⟨T, hT, rfl, q7⟩
      (fun z hz => hqK (hTs.subset hz))
  have hgF (x : lY ι κ L) (hx : x ∈ p7 ι κ L) :
      (g (F x) : lY ι κ L) = x := by
    have hFx : F x ∈ K.space := hKs.symm.subset ⟨x, hx, rfl⟩
    rw [hg ⟨F x, hFx⟩]
    have hh : (⟨F x, hFx⟩ : K.space) = H ⟨x, hx⟩ := Subtype.ext (hH ⟨x, hx⟩).symm
    rw [hh, H.symm_apply_apply]
  have hFg (z : s → ℝ × V3) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩, ← hH (H.symm ⟨z, hz⟩), H.apply_symm_apply]
  have hpD (z : P3) (hz : z ∈ Cube) : p z ∈ D := by
    apply (bUK H F g hH hg b.a0c ⟨q z, hqK hz⟩).mpr
    exact hA1.subset (hqA z hz)
  have hpi : InjOn p Cube := by
    intro z hz w hw h
    have hh : q z = q w := by
      rw [← hFg (q z) (hqK hz), ← hFg (q w) (hqK hw)]
      exact congrArg F h
    have aoW : Q ⟨z, hz⟩ = Q ⟨w, hw⟩ := Subtype.ext
      ((abR ⟨z, hz⟩).trans (hh.trans (abR ⟨w, hw⟩).symm))
    exact congrArg Subtype.val (Q.injective aoW)
  have aSN : p '' Cube = D := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hpD z hz
    · intro x hx
      have hFx : F x ∈ (A 1).space := hA1.symm.subset ⟨x, hx, rfl⟩
      let z := Q.symm ⟨F x, hFx⟩
      refine ⟨z, z.property, ?_⟩
      have hqz : q z = F x := (abR z).symm.trans
        (congrArg Subtype.val (Q.apply_symm_apply _))
      exact (congrArg (fun y => (g y : lY ι κ L)) hqz).trans
        (hgF x (b.a0c hx))
  let f : Cube → D := fun z => ⟨p z, hpD z z.property⟩
  have hfc : Continuous f := bG1.continuousOn.domRestrict.subtype_mk _
  have hfb : Function.Bijective f := by
    constructor
    · intro z w h
      exact Subtype.ext (hpi z.property w.property
        (congrArg (fun x : D => (x : lY ι κ L)) h))
    · intro x
      obtain ⟨z, hz, hzx⟩ := aSN.symm.subset x.property
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  let : CompactSpace Cube := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  let G : Cube ≃ₜ D := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hfb) hfc
  have hpA (z : P3) (hz : z ∈ Cube) : p z ∈ aCn ι κ L (3 / 2) ↔
      |z.1.1| = 1 ∨ |z.1.2| = 1 := by
    have hm := bUK H F g hH hg ft6 ⟨q z, hqK hz⟩
    change (g (q z) : lY ι κ L) ∈ _ ↔ _
    rw [hm]
    change q z ∈ F '' aCn ι κ L (3 / 2) ↔ _
    rw [← a5X, ← abR ⟨z, hz⟩]
    exact ayS ⟨z, hz⟩
  have ah0 (z : P3) (hz : z ∈ Cube) : p z ∈ frontier D ↔ z ∈ frontier Cube := by
    have hm := bUK H F g hH hg
      (b.ball.aoY.trans b.a0c) ⟨q z, hqK hz⟩
    change (g (q z) : lY ι κ L) ∈ _ ↔ _
    rw [hm]
    change q z ∈ F '' frontier D ↔ _
    rw [← hA2, ← abR ⟨z, hz⟩, fq, iPx ⟨z, hz⟩]
  have egX (i : Bool) : Square ×ˢ {if i then (1 : ℝ) else -1} ⊆ Cube := by
    rintro z ⟨hz, ht⟩
    refine ⟨hz, ?_⟩
    rw [show z.2 = if i then (1 : ℝ) else -1 from ht]
    cases i <;> norm_num
  have cQU (i : Bool) (z : P3) (hz : z ∈ Cube) :
      p z ∈ p '' (Square ×ˢ {if i then (1 : ℝ) else -1}) ↔
        z.2 = if i then 1 else -1 := by
    constructor
    · rintro ⟨w, hw, hwz⟩
      exact (hpi (egX i hw) hz hwz) ▸ hw.2
    · intro ht
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
  refine ⟨p, G, bG1, fun _ => rfl, hpi, aSN, hpA, ah0, cQU, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have hh := congrArg Prod.snd (hpi (egX false hw) (egX true hz) hwz)
    have hz1 : z.2 = 1 := hz.2
    have hw1 : w.2 = -1 := hw.2
    linarith
  · ext x
    constructor
    · rintro ((⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | hx)
      · apply (ah0 z (egX true hz)).mpr
        apply (iPx ⟨z, egX true hz⟩).mpr
        right
        rw [show z.2 = 1 from hz.2]
        norm_num
      · apply (ah0 z (egX false hz)).mpr
        apply (iPx ⟨z, egX false hz⟩).mpr
        right
        rw [show z.2 = -1 from hz.2]
        norm_num
      · exact mLo hx
    · intro hx
      obtain ⟨z, hz, rfl⟩ := aSN.symm.subset (b.ball.aoY hx)
      have hf := (iPx ⟨z, hz⟩).mp ((ah0 z hz).mp hx)
      rcases hf with ayS | ju
      · exact Or.inr ((hpA z hz).mpr ayS)
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ju with h | h
        · exact Or.inl (Or.inl ⟨z, ⟨hz.1, h⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨z, ⟨hz.1, h⟩, rfl⟩)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Half" => Icc (-(1 / 2 : ℝ)) (1 / 2)
local notation "atlas" => (fun _ : Unit => OpenPartialHomeomorph.refl V3)
def bhA (b : Bool) : Set ℝ :=
  Icc (if b then 0 else -(1 / 2)) (if b then 1 / 2 else 0)
def e1K (b : Bool) : Set (V2 × ℝ) :=
  (Rim ×ˢ bhA b) ∪
    (Disk ×ˢ {if b then (0 : ℝ) else -(1 / 2), if b then (1 / 2 : ℝ) else 0})
theorem f7I (b : Bool) : bhA b ⊆ Half := by
  cases b <;> intro t ht <;> simp only [bhA, Bool.false_eq_true, ↓reduceIte,
    mem_Icc] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
theorem f7J (b : Bool) : Disk ×ˢ bhA b ⊆ Disk ×ˢ I := by
  intro z hz
  have ht := f7I b hz.2
  exact ⟨hz.1, by constructor <;> linarith [ht.1, ht.2]⟩
theorem aaQE (b : Bool) :
    Disk ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)} ⊆ Disk ×ˢ bhA b := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rw [show z.2 = (if b then (1 / 2 : ℝ) else -(1 / 2)) from hz.2]
  cases b <;> norm_num [bhA]
private theorem qWF : c8 (ℝ × ℝ) Disk Rim := by
  have h := _root_.dO.brN
    (L := 8) (u := 0) (by norm_num)
  obtain ⟨e, he, heb⟩ := h.aXz (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  apply h.bnm sphere_subset_closedBall e.symm he.symm
  intro x
  have hx := heb (e.symm x)
  rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero] at hx
  exact hx.symm
theorem qWG (b : Bool) :
    c8 ((ℝ × ℝ) × ℝ) (Disk ×ˢ bhA b) (e1K b) := by
  exact qWF.prod (aa2 (by cases b <;> norm_num))
theorem aaQF (b : Bool) : e1K b ⊆ Disk ×ˢ bhA b :=
  (qWG b).1
variable {R : Set V3} {j : V2 → V3} (P : uY atlas R j)
theorem aaQG (b : Bool) :
    c8 (ℝ × ℝ) (P.adB b) (P.aw0 b) :=
  (qWF.prod_singleton (if b then (1 / 2 : ℝ) else -(1 / 2))).aqT
    P.kfV (b7z b) P.injective
theorem aaQH (b : Bool) :
    c8 ((ℝ × ℝ) × ℝ)
      (P.map '' (Disk ×ˢ bhA b)) (P.map '' e1K b) :=
  (qWG b).aqT P.kfV
    (f7J b) P.injective
theorem aaQI :
    (P.map '' (Disk ×ˢ bhA false)) ∪
      (P.map '' (Disk ×ˢ bhA true)) = P.wR := by
  rw [← image_union, ← prod_union]
  congr 2
  ext t
  simp only [bhA, Bool.false_eq_true, ↓reduceIte, mem_union, mem_Icc]
  constructor
  · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
  · intro h
    by_cases ht : t ≤ 0
    · exact Or.inl ⟨h.1, ht⟩
    · exact Or.inr ⟨le_of_not_ge ht, h.2⟩
theorem mLV :
    (P.map '' (Disk ×ˢ bhA false)) ∩
      (P.map '' (Disk ×ˢ bhA true)) = j '' Disk := by
  rw [← P.injective.image_inter (f7J false) (f7J true)]
  have hsource : (Disk ×ˢ bhA false) ∩ (Disk ×ˢ bhA true) =
      Disk ×ˢ {(0 : ℝ)} := by
    ext z
    simp only [bhA, Bool.false_eq_true, ↓reduceIte, mem_inter_iff,
      mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · intro h
      exact ⟨h.1.1, le_antisymm h.1.2.2 h.2.2.1⟩
    · rintro ⟨h, hz⟩
      rw [hz]
      norm_num [h]
  rw [hsource]
  ext x
  constructor
  · rintro ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨z,hz,(P.central z hz).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hz,rfl⟩,P.central z hz⟩
theorem qWH (b : Bool) : P.adB b ⊆ P.map '' e1K b := by
  apply image_mono
  intro z hz
  apply Or.inr
  refine ⟨hz.1, ?_⟩
  cases b
  · exact Or.inl hz.2
  · exact Or.inr hz.2
theorem aaQJ (b : Bool) :
    ((P.map '' e1K b) \ P.adB b).Nonempty := by
  have hz : (0 : V2) ∈ Disk := by simp
  have h0 : ((0 : V2), (0 : ℝ)) ∈ e1K b := by
    apply Or.inr
    refine ⟨hz, ?_⟩
    cases b <;> simp
  refine ⟨P.map (0,0), ⟨(0,0),h0,rfl⟩, ?_⟩
  rintro ⟨z,bCD,heq⟩
  have hh := P.injective (b7z b bCD)
    (f7J b (aaQF b h0)) heq
  have ht := congrArg Prod.snd hh
  have aB0 : z.2 = (if b then (1 / 2 : ℝ) else -(1 / 2)) := bCD.2
  cases b <;> norm_num at aB0 <;> linarith
theorem mLW (b : Bool) :
    Disjoint (P.adB b) (P.map '' (Disk ×ˢ bhA (!b))) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
  have hh := P.injective (f7J (!b) hw) (b7z b hz) heq
  have ht := congrArg Prod.snd hh
  have aB0 : z.2 = (if b then (1 / 2 : ℝ) else -(1 / 2)) := hz.2
  have a94 := hw.2
  cases b <;> simp only [Bool.not_false, Bool.not_true, bhA,
    Bool.false_eq_true, ↓reduceIte, mem_Icc] at aB0 a94 <;>
    linarith [a94.1,a94.2]
theorem qWI (b : Bool) :
    P.adB b ∩ frontier R = P.aw0 b := by
  apply Subset.antisymm
  · rintro _ ⟨⟨z,hz,rfl⟩,hx⟩
    exact ⟨z,⟨(P.proper z (b7z b hz)).mp hx,hz.2⟩,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    have hzd : z ∈ Disk ×ˢ {if b then (1 / 2 : ℝ) else -(1 / 2)} :=
      ⟨sphere_subset_closedBall hz.1,hz.2⟩
    exact ⟨⟨z,hzd,rfl⟩,(P.proper z (b7z b hzd)).mpr hz.1⟩
theorem aaQK (b : Bool) :
    P.map '' e1K b =
      ((P.map '' (Disk ×ˢ bhA b)) ∩ frontier R) ∪ P.adB b ∪ j '' Disk := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    rcases hz with hz | hz
    · have hzd : z ∈ Disk ×ˢ bhA b := ⟨sphere_subset_closedBall hz.1,hz.2⟩
      exact Or.inl (Or.inl ⟨⟨z,hzd,rfl⟩,
        (P.proper z (f7J b hzd)).mpr hz.1⟩)
    · have he : z.2 = 0 ∨ z.2 = (if b then (1 / 2 : ℝ) else -(1 / 2)) := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_prod, mem_insert_iff,
          mem_singleton_iff] at hz ⊢ <;> tauto
      rcases he with he | he
      · apply Or.inr
        refine ⟨z.1,hz.1,?_⟩
        simpa only [←he] using (P.central z.1 hz.1).symm
      · exact Or.inl (Or.inr ⟨z,⟨hz.1,he⟩,rfl⟩)
  · rintro x ((hx | hx) | hx)
    · obtain ⟨⟨z,hz,rfl⟩,hf⟩ := hx
      exact ⟨z,Or.inl ⟨(P.proper z (f7J b hz)).mp hf,hz.2⟩,rfl⟩
    · exact P.qWH b hx
    · obtain ⟨z,hz,rfl⟩ := hx
      refine ⟨(z,0),Or.inr ⟨hz,?_⟩,P.central z hz⟩
      cases b <;> simp
end PoincareMT.aY.uY
end
section
open Set Geometry aoI
namespace PoincareMT.aY.aeQ
open bc0
def kgl (b : Bool) : ℝ →ᴬ[ℝ] (ℝ × ℝ) :=
  if b then (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ 0)
  else (ContinuousAffineMap.const ℝ ℝ 0).prod (ContinuousAffineMap.id ℝ ℝ)
def cc2 {E : Type*} [Qc E] [Qf ℝ E]
    (F : (ℝ × ℝ) →ᴬ[ℝ] E) (c : Fin 3) (b : Bool) : ℝ →ᴬ[ℝ] E :=
  F.comp ((asg c).comp (kgl b))
theorem aaT9 (b : Bool) :
    Function.Injective (kgl b) := by
  intro s t h
  cases b
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h
theorem aaUa (b : Bool) (J : Set ℝ) :
    kgl b '' J = if b then J ×ˢ {0} else {0} ×ˢ J := by
  cases b
  · change (fun t : ℝ => (0,t)) '' J = {0} ×ˢ J
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by simp,ht⟩
    · rintro ⟨hp0,hpJ⟩
      exact ⟨p.2,hpJ,Prod.ext (mem_singleton_iff.mp hp0).symm rfl⟩
  · change (fun t : ℝ => (t,0)) '' J = J ×ˢ {0}
    ext p
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨ht,by simp⟩
    · rintro ⟨hpJ,hp0⟩
      exact ⟨p.1,hpJ,Prod.ext rfl (mem_singleton_iff.mp hp0).symm⟩
theorem qXT
    {E : Type*} [Qc E] [Qf ℝ E]
    (F : (ℝ × ℝ) →ᴬ[ℝ] E) (hF : Function.Injective F) (c : Fin 3) (b : Bool) :
    Function.Injective (cc2 F c b) :=
  hF.comp ((cwH c).injective.comp (aaT9 b))
theorem iPT
    {E : Type*} [Qc E] [Qf ℝ E]
    (F : (ℝ × ℝ) →ᴬ[ℝ] E) (c : Fin 3) (b : Bool) (J : Set ℝ) :
    cc2 F c b '' J =
      F '' (asg c '' (if b then J ×ˢ {0} else {0} ×ˢ J)) := by
  rw [←aaUa b J,image_image,image_image]
  rfl
theorem aaT7
    {E : Type*} [Qc E] [Qf ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (F : (ℝ × ℝ) →ᴬ[ℝ] E) (hF : Function.Injective F)
    (am4 : F '' vertices = (s : Set E)) (c : Fin 3) (b : Bool) :
    ({cc2 F c b 0,cc2 F c b 1} : Finset E) ∈ K.faces ∧
      ({cc2 F c b 0,cc2 F c b 1} : Finset E) ⊆ s ∧
      ({cc2 F c b 0,cc2 F c b 1} : Finset E).card = 2 := by
  have hv (t : ℝ) (ht : t = 0 ∨ t = 1) : cc2 F c b t ∈ (s : Set E) := by
    apply am4.subset
    apply mem_image_of_mem F
    apply (aaQj c).subset
    apply mem_image_of_mem (asg c)
    rcases ht with rfl | rfl <;> cases b <;> norm_num [kgl,vertices]
  have hsub : ({cc2 F c b 0,cc2 F c b 1} : Finset E) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv 0 (Or.inl rfl)
    · exact Finset.mem_singleton.mp hx ▸ hv 1 (Or.inr rfl)
  have hne : cc2 F c b 0 ≠ cc2 F c b 1 :=
    fun he => zero_ne_one (qXT F hF c b he)
  exact ⟨K.down_closed hs hsub ⟨_,Finset.mem_insert_self _ _⟩,hsub,by simp [hne]⟩
theorem aaT6
    {E : Type*} [Qc E] [Qf ℝ E]
    (F : (ℝ × ℝ) →ᴬ[ℝ] E) (hF : Function.Injective F) (c : Fin 3)
    {M Q T D Z : Set E} {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hDZ : Disjoint D Z)
    (hMQ : M ∩ Q = F '' (asg c '' bKf a b u v))
    (hMT : M ∩ T = D ∪ Z)
    (hDQ : D ∩ Q = F '' (asg c '' ({(0,b),(a,0)} : Set (ℝ × ℝ))))
    (hZQ : Z ∩ Q = F '' (asg c '' ({(0,v),(u,0)} : Set (ℝ × ℝ)))) :
    a < u ∧ b < v ∧
      Disjoint (cc2 F c false '' Ioo b v) T ∧
      Disjoint (cc2 F c true '' Ioo a u) T ∧
      cc2 F c false b ∈ T ∧ cc2 F c true a ∈ T ∧
      cc2 F c false v ∈ T ∧ cc2 F c true u ∈ T := by
  have h := aaTw (F ∘ asg c) (hF.comp (cwH c).injective)
    ha hb hu hv hDZ (by simpa only [image_image,Function.comp_def] using hMQ) hMT
    (by simpa only [image_image,Function.comp_def] using hDQ)
    (by simpa only [image_image,Function.comp_def] using hZQ)
  rw [iPT,iPT]
  simp only [Bool.false_eq_true,if_false,if_true,image_image]
  exact h
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "Source" => SProd.sprod Disk (Icc (-1 : ℝ) 1)
local notation "J" => Icc (-(1/2 : ℝ)) (1/2)
theorem aaRJ
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R S : Set X} {j : V2 → X}
    (P : uY e R j) (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {T : Set E} (hTK : T ⊆ K.space)
    (hP : MapsTo P.map Source (interior (g '' T))) (hS : S ⊆ g '' K.space)
    (v : Fin 2 → Set V3) {r₀ : Set V3}
    (hv : ∀ b, c8 (ℝ × ℝ) (v b) r₀)
    (oL : v 0 ∪ v 1 = Sphere) (hinter : v 0 ∩ v 1 = r₀)
    (sW : P.map '' (Rim ×ˢ J) ⊆ S)
    (hcenter : P.map '' (Rim ×ˢ {(0 : ℝ)}) = s.map '' r₀)
    (hopen : IsOpen ((Subtype.val : S → X) ⁻¹'
      (P.map '' (Rim ×ˢ Ioo (-(1/2 : ℝ)) (1/2)))))
    (k q : Bool → Set V3)
    (hk : ∀ b, c8 (ℝ × ℝ) (k b) (q b) ∧ k b ⊆ Sphere ∧
      s.map '' q b = P.aw0 b ∧ (s.map '' k b) ∩ P.wR = s.map '' q b)
    (hcover : ((s.map '' k true) ∪ (s.map '' k false)) ∪
      (P.map '' (Rim ×ˢ J)) = S) :
    ∃ side : Bool → Fin 2, side false ≠ side true ∧
      ∀ b : Bool,
        let raw := (s.map '' v (side b)) ∪ (j '' Disk)
        let separated := (s.map '' k b) ∪ P.adB b
        let A := K.space ∩ g ⁻¹' raw
        let B := K.space ∩ g ⁻¹' separated
        g '' A = raw ∧ g '' B = separated ∧
          ∃ h : E → E, fF h A ∧ InjOn h A ∧ h '' A = B ∧
            EqOn h id (K.space ∩ g ⁻¹' (s.map '' k b)) ∧
            EqOn h id (A \ g ⁻¹' interior (g '' T)) ∧
            (∀ x ∈ A, h x ∈ T ↔ x ∈ T) ∧
            (∃ G : (A ∩ T : Set E) ≃ₜ (B ∩ T : Set E),
              ∀ x : (A ∩ T : Set E), (G x : E) = h x) ∧
            ∀ (Z r : Set E), c8 (ℝ × ℝ) Z r → Z ⊆ A → Z ⊆ T →
              Disjoint (g '' r) (interior (g '' T)) →
              c8 (ℝ × ℝ) (h '' Z) r ∧ EqOn h id r ∧ h '' Z ⊆ T ∧
                (h '' Z) \ g ⁻¹' interior (g '' T) = Z \ g ⁻¹' interior (g '' T) ∧
                ((∀ x ∈ g '' Z, connectedComponentIn (raw ∩ (g '' T)) x = g '' Z) →
                  ∀ x ∈ g '' (h '' Z),
                    connectedComponentIn (separated ∩ (g '' T)) x = g '' (h '' Z)) := by
  obtain ⟨side,kH,aqU⟩ := P.aaSi s v hv oL
    hinter sW hcenter hopen k q hk hcover
  obtain ⟨f,hf,hfi,hfK,hfg,o7,aeF⟩ :=
    P.aaSy s he K hK hg hgi hTK hP hS k q hk
  refine ⟨side,kH,?_⟩
  intro b
  let D := K.space ∩ g ⁻¹' (s.map '' k b)
  let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
  let t := if b then (1/2 : ℝ) else -(1/2)
  let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
  let N := Disk ×ˢ {t}
  let A := D ∪ f '' C
  let B := D ∪ f '' N
  have aBf : C ⊆ Source := by
    rintro ⟨x,u⟩ (⟨hx,hu⟩ | ⟨hx,hu⟩)
    · exact ⟨hx,by rw [show u = 0 from hu]; norm_num⟩
    · refine ⟨sphere_subset_closedBall hx,?_⟩
      cases b <;> dsimp [I] at hu <;> constructor <;> linarith [hu.1,hu.2]
  have bqs : N ⊆ Source := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine ⟨hx,?_⟩
    rw [show u = t from hu]
    cases b <;> norm_num [t]
  have egc : g '' D = s.map '' k b := by
    rw [image_inter_preimage]
    apply inter_eq_right.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply hS
    rw [s.map_eq ⟨x,(hk b).2.1 hx⟩]
    exact (s.parametrization ⟨x,(hk b).2.1 hx⟩).property
  have qXr (U : Set (V2 × ℝ)) (hU : U ⊆ Source) :
      g '' (f '' U) = P.map '' U := by
    rw [←image_comp]
    exact image_congr (fun x hx => hfg x (hU hx))
  obtain ⟨_,_,_,mMv,_,_,_,_⟩ := P.qXa b
  have dtE : g '' A = (s.map '' v (side b)) ∪ (j '' Disk) := by
    rw [image_union,egc,qXr C aBf,mMv,(aqU b).2]
    ac_rfl
  have a8c : g '' B = (s.map '' k b) ∪ P.adB b := by
    rw [image_union,egc,qXr N bqs]
    rfl
  have hAK : A ⊆ K.space := union_subset inter_subset_left (by
    rintro _ ⟨z,hz,rfl⟩
    exact hfK (aBf hz))
  have hBK : B ⊆ K.space := union_subset inter_subset_left (by
    rintro _ ⟨z,hz,rfl⟩
    exact hfK (bqs hz))
  have hpre (U : Set E) (hUK : U ⊆ K.space) : K.space ∩ g ⁻¹' (g '' U) = U := by
    apply Subset.antisymm
    · rintro x ⟨hx,y,hy,hyx⟩
      exact (hgi (hUK hy) hx hyx) ▸ hy
    · exact fun x hx => ⟨hUK hx,mem_image_of_mem g hx⟩
  have aH8 : K.space ∩ g ⁻¹' ((s.map '' v (side b)) ∪ (j '' Disk)) = A := by
    rw [←dtE]
    exact hpre A hAK
  have aUp : K.space ∩ g ⁻¹' ((s.map '' k b) ∪ P.adB b) = B := by
    rw [←a8c]
    exact hpre B hBK
  dsimp only
  rw [aH8,aUp]
  refine ⟨dtE,a8c,?_⟩
  obtain ⟨h,hh,hhi,hAB,hfix,hsupport,hpres,adi,aj9⟩ := aeF b
  refine ⟨h,hh,hhi,hAB,hfix,hsupport,hpres,adi,?_⟩
  intro Z r hZ hZA hZT hr
  have hout := aj9 Z r hZ hZA hZT hr
  dsimp only [A,B,C,N,D,I,t] at dtE a8c
  simpa only [dtE,a8c] using hout
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "B" => agD (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
theorem abZa
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hcomp : j3 e (wQ phi b (a + p)))
    (hN : Qb (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hAB : Disjoint (v7 phi (a : C)) (v7 phi (b : C)))
    (a8r : arQ e (wQ phi a b) (frontier (wQ phi a b)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (kO : ∀ z : D, j z ∉ frontier R)
    (rim : C(Q, frontier (wQ phi a b)))
    (lW : ∀ z : Q, (rim z : X) = j z)
    (bNk : ∀ z : Q, j z ∈ v7 phi (a : C))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ (psi : C(H, H)) (A : Set X), Qb A ∧ A ⊆ interior R ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      Qb (wQ psi a b) ∧ j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      v7 psi (b : C) = v7 phi (b : C) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧
      Qb (wQ psi b (a + p)) ∧ j3 e (wQ psi b (a + p)) ∧
      frontier (wQ psi b (a + p)) = (wQ psi b (a + p) ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      ∃ aLy : arQ e (wQ psi a b) (frontier (wQ psi a b)),
        aLy.complexity < a8r.complexity := by
  obtain ⟨psi, A, hA, hAR, nT, aad, hF, hF0, hc, cJ8, hf', hu, hB,
      model, hdec⟩ :=
    abY8 hd jw F0 ha hab hb hN he cW hAB a8r
      hj hi hjN kZ kO rim lW bNk anv
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  exact ⟨psi, A, hA, hAR, nT, aad, hF, hF0, hc, cJ8, hf', hu, hB,
    bRh psi b (a + p),
    rpq phi psi ha hab hb hcomp cJ8 hf'
      hA.isClosed hAR nT,
    rpr psi ha hab hb cJ8 hf', model, hdec⟩
theorem abZb
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hd : aex (Fin 1) (Fin 2) L d)
    {phi : C(H, H)}
    (jw : aa8 e d (acD (Fin 1) (Fin 2) L phi))
    (F0 : (ContinuousMap.id H).HomotopyRel phi B)
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + p)
    (hcomp : j3 e (wQ phi b (a + p)))
    (hN : Qb (wQ phi a b)) (he : j3 e (wQ phi a b))
    (cW : frontier (wQ phi a b) = (wQ phi a b ∩ frontier R) ∪
      (v7 phi (a : C) ∪ v7 phi (b : C)))
    (hAB : Disjoint (v7 phi (a : C)) (v7 phi (b : C)))
    (a8r : arQ e (wQ phi a b) (frontier (wQ phi a b)))
    {j : V2 → X} (hj : e5 e j D)
    (hi : Topology.IsEmbedding (fun z : D => j z)) (hjN : MapsTo j D (wQ phi a b))
    (kZ : ∀ z : D, j z ∈ frontier (wQ phi a b) ↔ (z : V2) ∈ Q)
    (kO : ∀ z : D, j z ∉ frontier R)
    (rim : C(Q, frontier (wQ phi a b)))
    (lW : ∀ z : Q, (rim z : X) = j z)
    (bNk : ∀ z : Q, j z ∈ v7 phi (b : C))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (dO.acZ.map rim.continuous)) ≠ 1) :
    ∃ (psi : C(H, H)) (A : Set X), Qb A ∧ A ⊆ interior R ∧
      (∀ x : H, ((aoO (Fin 1) (Fin 2) L).symm x : X) ∉ interior A →
        psi x = phi x) ∧
      aa8 e d (acD (Fin 1) (Fin 2) L psi) ∧
      Nonempty (phi.HomotopyRel psi B) ∧ Nonempty ((ContinuousMap.id H).HomotopyRel psi B) ∧
      Qb (wQ psi a b) ∧ j3 e (wQ psi a b) ∧
      frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      v7 psi (a : C) = v7 phi (a : C) ∧
      psi ⁻¹' B = phi ⁻¹' B ∧
      Qb (wQ psi b (a + p)) ∧ j3 e (wQ psi b (a + p)) ∧
      frontier (wQ psi b (a + p)) = (wQ psi b (a + p) ∩ frontier R) ∪
        (v7 psi (a : C) ∪ v7 psi (b : C)) ∧
      ∃ aLy : arQ e (wQ psi a b) (frontier (wQ psi a b)),
        aLy.complexity < a8r.complexity := by
  obtain ⟨psi, A, hA, hAR, nT, aad, hF, hF0, hc, cJ8, hf, hu, hB,
      model, hdec⟩ :=
    abY7 hd jw F0 ha hab hb hN he
      (by simpa only [union_comm] using cW) hAB.symm a8r
      hj hi hjN kZ kO rim lW bNk anv
  have hf' : frontier (wQ psi a b) = (wQ psi a b ∩ frontier R) ∪
      (v7 psi (a : C) ∪ v7 psi (b : C)) := by
    simpa only [union_comm] using hf
  let : T2Space ((Fin 2 → ℝ) ⧸ (afI (Fin 2)).toAddSubgroup) :=
    (aHc (Fin 2)).isEmbedding.t2Space
  exact ⟨psi, A, hA, hAR, nT, aad, hF, hF0, hc, cJ8, hf', hu, hB,
    bRh psi b (a + p),
    rpq phi psi ha hab hb hcomp cJ8 hf'
      hA.isClosed hAR nT,
    rpr psi ha hab hb cJ8 hf', model, hdec⟩
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.cpf
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem qUf
    {X ι E F : Type*} [Qd X]
    [Qc E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {c₀ : P2 → E} {c₁ : P2 → F}
    (hc₀ : fF c₀ source) (hi₀ : InjOn c₀ source)
    (hc₁ : fF c₁ source) (hi₁ : InjOn c₁ source)
    {D U Q : Set E} {B V : Set F}
    (hD : c8 P2 D (U ∪ c₀ '' arm 0))
    (hB : c8 P2 B (V ∪ c₁ '' arm 1))
    (hU : c8 ℝ U {c₀ (0, 0), c₀ (1, 0)})
    (hV : c8 ℝ V {c₁ (0, 1), c₁ (1, 1)})
    (hUW : U ∩ (c₀ '' arm 0) = {c₀ (0, 0), c₀ (1, 0)})
    (hVZ : V ∩ (c₁ '' arm 1) = {c₁ (0, 1), c₁ (1, 1)})
    (kS : D ∩ (c₀ '' aow false) = c₀ '' arm 0)
    (o9 : D ∩ Q = U)
    (hcQ : ∀ p ∈ source, c₀ p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1)
    (f₀ : E → X) (f₁ : F → X) (hf₁ : e5 e f₁ B) (eCk : InjOn f₁ B)
    {τ : C3 → X} (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    {A T R : Set X} (hBA : f₁ '' B ⊆ A) (hBT : Disjoint (f₁ '' B) T)
    (hA : ∀ z ∈ iG, τ z ∈ A ↔ z.1.2 = z.1.1)
    (hT : ∀ z ∈ iG, τ z ∈ T ↔ z.1.2 = -z.1.1)
    (hBR : MapsTo f₁ B R) (hτR : MapsTo τ iG R)
    (aCk : ∀ x ∈ B, f₁ x ∈ frontier R ↔ x ∈ V)
    (a4U : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (f7k : ∀ t : I, f₀ (c₀ ((t : ℝ), -1)) = τ ((-1, 1), (t : ℝ)))
    (iO7 : ∀ t : I, f₁ (c₁ ((t : ℝ), 1)) = τ ((1, 1), (t : ℝ))) :
    ∃ v : E → X, e5 e v (D ∪ c₀ '' aow false) ∧
      InjOn v (D ∪ c₀ '' aow false) ∧ EqOn v f₀ (c₀ '' arm (-1)) ∧
      (v '' (D ∪ c₀ '' aow false)) ∩ A = f₁ '' B ∧
      (v '' (D ∪ c₀ '' aow false)) ∩ T = f₀ '' (c₀ '' arm (-1)) ∧
      v '' (D ∪ c₀ '' aow false) = f₁ '' B ∪
        τ '' ((Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)}) ×ˢ I) ∧
      MapsTo v (D ∪ c₀ '' aow false) R ∧
      ∀ x ∈ D ∪ c₀ '' aow false, v x ∈ frontier R ↔ x ∈ Q := by
  obtain ⟨H, hH, bkv, hHU, _⟩ := acv0
    hc₀ hi₀ hc₁ hi₁ hD hB hU hV hUW hVZ
  obtain ⟨u, hu, aw6⟩ := hH
  have azI : MapsTo u D B := by
    intro x hx
    rw [← aw6 ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have hui : InjOn u D := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((aw6 ⟨x, hx⟩).trans (hxy.trans (aw6 ⟨y, hy⟩).symm))))
  have dgx : u '' D = B := by
    apply Subset.antisymm azI.image_subset
    intro x hx
    obtain ⟨y, hy⟩ := H.surjective ⟨x, hx⟩
    exact ⟨y, y.property, (aw6 y).symm.trans (congrArg Subtype.val hy)⟩
  have k7i (t : I) (hx : c₀ ((t : ℝ), 0) ∈ D) :
      u (c₀ ((t : ℝ), 0)) = c₁ ((t : ℝ), 1) :=
    (aw6 ⟨_, hx⟩).symm.trans (bkv t hx)
  obtain ⟨g, hg, hgi, ag6, ax9⟩ := acv1 hτ hτi hc₀ hi₀
  obtain ⟨K, hK, hKD, hKu⟩ := hu
  have lP : e5 e (f₁ ∘ u) K.space :=
    hf₁.afH K hK ⟨K, hK, rfl, hKu⟩
      (fun x hx ↦ azI (hKD.subset hx))
  have kF := ((aa2 (show (0 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 0 by norm_num))).aqT
      hc₀ (bNo false) hi₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := kF
  change L.space = c₀ '' aow false at hLs
  have bix : e5 e g L.space := by rw [hLs]; exact hg
  have hcenter (x : E) (hx : x ∈ D) (hy : x ∈ c₀ '' aow false) :
      (f₁ ∘ u) x = g x := by
    obtain ⟨p, hp, rfl⟩ := kS.subset ⟨hx, hy⟩
    have hp0 : p.2 = 0 := hp.2
    have bHP : p = (p.1, 0) := Prod.ext rfl hp0
    rw [bHP] at hx ⊢
    rw [Function.comp_apply, k7i ⟨_, hp.1⟩ hx, iO7 ⟨_, hp.1⟩,
      ag6 _ (show (p.1, 0) ∈ aow false from ⟨hp.1, by norm_num⟩)]
    simp only [ftU, mul_zero, zero_add]
  obtain ⟨v, hv, hvD, hvH⟩ := _root_.dO.bJ8 he K L hK hL
    lP bix (fun x hx hy ↦ hcenter x (hKD.subset hx) (hLs.subset hy))
  have ej8 : EqOn v (f₁ ∘ u) D := hKD ▸ hvD
  have eEQ : EqOn v g (c₀ '' aow false) := hLs ▸ hvH
  have bY1 : e5 e v (D ∪ c₀ '' aow false) := by
    simpa only [hKD, hLs] using hv
  have rBc (p : P2) (hp : p ∈ aow false) : g (c₀ p) ∈ A ↔ p.2 = 0 := by
    rw [ag6 p hp, hA _ (dIh hp)]
    change 1 = 2 * p.2 + 1 ↔ p.2 = 0
    constructor <;> intro h <;> linarith
  have rBd (p : P2) (hp : p ∈ aow false) : g (c₀ p) ∈ T ↔ p.2 = -1 := by
    rw [ag6 p hp, hT _ (dIh hp)]
    change 1 = -(2 * p.2 + 1) ↔ p.2 = -1
    constructor <;> intro h <;> linarith
  have mD (x y : E) (hx : x ∈ D) (hy : y ∈ c₀ '' aow false)
      (hxy : v x = v y) : x = y := by
    obtain ⟨p, hp, rfl⟩ := hy
    have hpA : g (c₀ p) ∈ A := by
      rw [← eEQ ⟨p, hp, rfl⟩, ← hxy, ej8 hx]
      exact hBA ⟨u x, azI hx, rfl⟩
    have hp0 := (rBc p hp).mp hpA
    have hyD : c₀ p ∈ D := (kS.superset ⟨p, ⟨hp.1, hp0⟩, rfl⟩).1
    exact hui hx hyD (eCk (azI hx) (azI hyD)
      ((ej8 hx).symm.trans (hxy.trans (ej8 hyD))))
  have hvi : InjOn v (D ∪ c₀ '' aow false) := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hui hx hy (eCk (azI hx) (azI hy)
        ((ej8 hx).symm.trans (hxy.trans (ej8 hy))))
    · exact mD x y hx hy hxy
    · exact (mD y x hy hx hxy.symm).symm
    · exact hgi hx hy ((eEQ hx).symm.trans (hxy.trans (eEQ hy)))
  have nfR : c₀ '' arm (-1) ⊆ c₀ '' aow false := by
    apply image_mono
    intro p hp
    exact ⟨hp.1, by rw [show p.2 = -1 from hp.2]; norm_num⟩
  have aas : EqOn v f₀ (c₀ '' arm (-1)) := by
    rintro x ⟨p, hp, rfl⟩
    rw [eEQ (nfR ⟨p, hp, rfl⟩), ag6 p (by
      exact ⟨hp.1, by rw [show p.2 = -1 from hp.2]; norm_num⟩)]
    have bHP : p = (p.1, -1) := Prod.ext rfl hp.2
    rw [bHP, f7k ⟨_, hp.1⟩, ftU]
    norm_num
  have himage : v '' (D ∪ c₀ '' aow false) = f₁ '' B ∪
      τ '' ((Icc (-1 : ℝ) 1 ×ˢ {(1 : ℝ)}) ×ˢ I) := by
    rw [image_union, image_congr ej8, image_comp, dgx, image_congr eEQ, ax9]
  refine ⟨v, bY1, hvi, aas, ?_, ?_, himage, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro z ⟨⟨x, hx | hx, rfl⟩, hz⟩
      · exact ⟨u x, azI hx, (ej8 hx).symm⟩
      · obtain ⟨p, hp, rfl⟩ := hx
        have hp0 := (rBc p hp).mp ((eEQ ⟨p, hp, rfl⟩) ▸ hz)
        have hxD := (kS.superset ⟨p, ⟨hp.1, hp0⟩, rfl⟩).1
        exact ⟨u (c₀ p), azI hxD, (ej8 hxD).symm⟩
    · intro z hz
      exact ⟨himage.superset (Or.inl hz), hBA hz⟩
  · apply Subset.antisymm
    · rintro z ⟨⟨x, hx | hx, rfl⟩, hz⟩
      · exact (Set.disjoint_left.mp hBT ⟨u x, azI hx, (ej8 hx).symm⟩ hz).elim
      · obtain ⟨p, hp, rfl⟩ := hx
        have acv2 := (rBd p hp).mp ((eEQ ⟨p, hp, rfl⟩) ▸ hz)
        have rBe : c₀ p ∈ c₀ '' arm (-1) := ⟨p, ⟨hp.1, acv2⟩, rfl⟩
        exact ⟨c₀ p, rBe, (aas rBe).symm⟩
    · rintro z ⟨x, hx, rfl⟩
      refine ⟨⟨x, Or.inr (nfR hx), aas hx⟩, ?_⟩
      obtain ⟨p, hp, rfl⟩ := hx
      rw [← aas ⟨p, hp, rfl⟩, eEQ (nfR ⟨p, hp, rfl⟩)]
      exact (rBd p (by exact ⟨hp.1, by rw [show p.2 = -1 from hp.2]; norm_num⟩)).mpr hp.2
  · intro x hx
    rcases hx with hx | hx
    · rw [ej8 hx]
      exact hBR (azI hx)
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [eEQ ⟨p, hp, rfl⟩, ag6 p hp]
      exact hτR (dIh hp)
  · intro x hx
    rcases hx with hx | hx
    · rw [ej8 hx, Function.comp_apply, aCk _ (azI hx), ← aw6 ⟨x, hx⟩,
        ← hHU ⟨x, hx⟩, ← o9]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [eEQ ⟨p, hp, rfl⟩, ag6 p hp, a4U _ (dIh hp)]
      exact (hcQ p (bNo false hp)).symm
end PoincareMT.aY.dO.Annuli.cpf
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "L" => afI (Fin 1)
local notation "T" => (Fin 1 → ℝ) ⧸ Submodule.toAddSubgroup (afI (Fin 1))
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H0" => abh (Fin 2) (Fin 1) L
local notation "B0" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
private instance : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
theorem ab0p
    {α β : Type*} {e : α → Qa X V3}
    {d : β → Qa X V3}
    (hI : alo e R) (hd : aex (Fin 2) (Fin 1) L d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 2) (Fin 1) L phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    (j : V2 → X) (hj : e5 e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z)) (hDR : MapsTo j D R)
    (kZ : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    (lW : ∀ z ∈ Q, j z = dKc L z)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ ∃ P : uY e R j,
      MapsTo P.map (D ×ˢ I) U ∧
      (∀ z ∈ Q, ∀ t ∈ I, P.map (z, t) = aFE (z, a * t)) ∧
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-v) v)))) ∧
      j3 e P.vY ∧ Qb P.vY ∧
      Nonempty (adW e P.vY (frontier P.vY)) ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      ∃ (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
        (u : E → X),
        e5 e u (D ×ˢ Icc (a / 2) (p - a / 2)) ∧
        (∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X)) ∧
        EqOn u (P.cju a) (aWM (a / 2) (p - a / 2)) ∧
        (∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E),
          u z ∈ frontier P.vY ↔ (z : E) ∈ aWM (a / 2) (p - a / 2)) ∧
        (∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2)) ∧
        (∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2))) ∧
        ∀ z ∈ Q, ∀ t ∈ Icc (a / 2) (p - a / 2),
          u (z, t) = aFE (z, t) := by
  classical
  let : CompactSpace T := a4X.symm.compactSpace
  let : T2Space T := a4X.isEmbedding.t2Space
  have hR : Qb R := (isCompact_closedBall (0 : V2) 1).prod isCompact_univ
  obtain ⟨a, ha, a8q, P, hPU, hmark, hopen, heK, hK, _,
    hint, cW, adq, hcover, _hne, s, Ls, HB, c, _hL, _hc, _hi, _hinside,
    _hbase, _hproperC, δ, _hδ, _hδsmall, _hopenC, _hlevel, _hlevelInt, Db, _hDbR,
    _hDb, _heq, _hcore, ⟨b⟩⟩ :=
    achZ hI hd phi jw F j hj hemb hDR kZ lW hU hDU
  have kF : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw) :=
    (hopen (1 / 2) (by norm_num) (by norm_num)).1
  have hC := rwG hd phi jw F
    (half_pos ha) (by norm_num at a8q ⊢; linarith : a / 2 < p / 2)
  obtain ⟨H, u, hu, hvalue, fq, hmem, jG, j4, ahi⟩ :=
    P.ach0 hI.1 hR kF ha a8q hmark hC b
  exact ⟨a, ha, a8q, P, hPU, hmark, hopen, heK, hK, ⟨b⟩,
    hint, cW, adq, hcover, H, u, hu, hvalue, fq, hmem,
    jG, j4, ahi⟩
end PoincareMT.aY
end
