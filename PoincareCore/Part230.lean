/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Filter.Bases.Finite
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import PoincareCore.Part224
import PoincareCore.Part226
import PoincareCore.Part227
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => NormedAddCommGroup
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => IsCompact
local notation:max "Qf" => Continuous
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => LocallyPathConnectedSpace
local notation:max "Qi" => DiscreteTopology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private theorem zPr
    {ι X : Type*} [Finite ι] (D : ι → Set X) {R : Real} (hR : 0 < R) :
    ∃ w : ι → Real, (∀ i, 0 < w i ∧ w i < R) ∧
      ∀ i j, D i ⊂ D j → 2 * w i < w j := by
  classical
  let := Fintype.ofFinite ι
  let S (i : ι) := Finset.univ.filter (fun j => D j ⊆ D i)
  let n (i : ι) := (S i).card
  let c : Real := R / 3 ^ (Fintype.card ι + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hn (i : ι) : n i ≤ Fintype.card ι := Finset.card_le_card (Finset.filter_subset _ _)
  have horder (i j : ι) (hij : D i ⊂ D j) : n i < n j := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hk).2.trans hij.subset⟩
    · intro heq
      have hj : j ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl⟩
      rw [← heq] at hj
      exact hij.not_superset (Finset.mem_filter.mp hj).2
  refine ⟨fun i => c * 3 ^ n i, ?_, ?_⟩
  · intro i
    refine ⟨mul_pos hc (by positivity), ?_⟩
    have hp : (3 : Real) ^ n i < 3 ^ (Fintype.card ι + 1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_of_le (hn i))
    have hh := mul_lt_mul_of_pos_left hp hc
    have heq : c * 3 ^ (Fintype.card ι + 1) = R := by
      dsimp [c]
      exact div_mul_cancel₀ R (by positivity)
    rwa [heq] at hh
  · intro i j hij
    have hp : (3 : Real) ^ (n i + 1) ≤ 3 ^ n j :=
      pow_le_pow_right₀ (by norm_num) (horder i j hij)
    rw [pow_succ] at hp
    have hpos : 0 < c * 3 ^ n i := mul_pos hc (by positivity)
    have hm := mul_le_mul_of_nonneg_left hp hc.le
    nlinarith
theorem zPs
    {ι : Type*} [Finite ι] {v : E3} (hv : ‖v‖ = 1) (b : Real)
    (A : ι → (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (a8Y : Pairwise (fun i j => Disjoint
      (A i '' sphere (0 : Hemisphere.Plane v) 1)
      (A j '' sphere (0 : Hemisphere.Plane v) 1)))
    {R : Real} (hR : 0 < R) :
    ∃ w : ι → Real, ∃ hw : ∀ i, 0 < w i,
      (∀ i, w i < R) ∧
      (∀ i j, A i '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A j '' ball 0 1 →
        2 * w i < w j) ∧
      Pairwise (fun i j => Disjoint
        (agE hv b (w i) (hw i).ne' (A i) '' ah3 v)
        (agE hv b (w j) (hw j).ne' (A j) '' ah3 v)) := by
  let J : Hemisphere.Plane v ≃ₗᵢ[Real] E2 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro h; simp [h] at hv)).repr
  let : Nontrivial (Hemisphere.Plane v) := Module.nontrivial_of_finrank_pos
    (R := Real) (by rw [J.toLinearEquiv.finrank_eq]; norm_num)
  have hdim : 1 < Module.rank Real (Hemisphere.Plane v) := by
    rw [← Module.finrank_eq_rank, J.toLinearEquiv.finrank_eq]
    norm_num
  obtain ⟨w, hw, jg⟩ := zPr
    (fun i => A i '' closedBall (0 : Hemisphere.Plane v) 1) hR
  have hstrict (i j : ι)
      (hij : A i '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A j '' ball 0 1) :
      A i '' closedBall (0 : Hemisphere.Plane v) 1 ⊂ A j '' closedBall 0 1 := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨hij.trans (image_mono ball_subset_closedBall), ?_⟩
    intro heq
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty
      (E := Hemisphere.Plane v) (x := 0)).mpr (show (0 : Real) ≤ 1 by norm_num)
    have hm : A j x ∈ A i '' closedBall (0 : Hemisphere.Plane v) 1 := by
      rw [heq]
      exact mem_image_of_mem _ (sphere_subset_closedBall hx)
    obtain ⟨y, hy, he⟩ := hij hm
    have hyx := (A j).injective he
    subst y
    exact (ne_of_lt (mem_ball_zero_iff.mp hy)) (mem_sphere_zero_iff_norm.mp hx)
  have hs (i j : ι) (hij : A i '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A j '' ball 0 1) :
      2 * w i < w j := jg i j (hstrict i j hij)
  refine ⟨w, fun i => (hw i).1, fun i => (hw i).2, hs, ?_⟩
  intro i j hij
  rcases (A i).toHomeomorph.f26 (A j).toHomeomorph
    hdim (a8Y hij) with hd | ake | ake
  · exact qxO hv b (w i) (w j)
      (hw i).1 (hw j).1 (A i) (A j) hd
  · exact mvB hv b (w i) (w j)
      (hw i).1 (hw j).1 (A i) (A j) ake (hs i j ake)
  · exact (mvB hv b (w j) (w i)
      (hw j).1 (hw i).1 (A j) (A i) ake (hs j i ake)).symm
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
structure ama (f : S2 -> E3) where
  v : S2
  D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞
  cDk : ∃ K : Set E3, Qe K ∧ ∀ y ∉ K, D y = y
  embedding : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun p => D (f p))
  mrY : {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
    (fun q => inner Real (v : E3) (D (f q))) p = 0}.Finite
  mrZ : InjOn (fun p => inner Real (v : E3) (D (f p)))
    {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (D (f q))) p = 0}
  coordinates : ∀ p : S2, mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (D (f q))) p = 0 ->
    ∃ (e : Qa E2 S2) (σ : Fin 2 -> Real),
      (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source ∧
      ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, inner Real (v : E3) (D (f (e x))) =
        inner Real (v : E3) (D (f p)) + ∑ i : Fin 2, σ i * x i ^ 2
  cuts : Finset Real
  regular : ∀ c ∈ cuts, ∀ p, inner Real (v : E3) (D (f p)) = c ->
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (v : E3) (D (f q))) p ≠ 0
  j6K : ∀ p q : S2,
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun r => inner Real (v : E3) (D (f r))) p = 0 ->
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun r => inner Real (v : E3) (D (f r))) q = 0 ->
    inner Real (v : E3) (D (f q)) ∈ connectedComponentIn (cuts : Set Real)ᶜ
      (inner Real (v : E3) (D (f p))) -> p = q
  tree : beu v cuts (fun p => D (f p))
  j6J : tree.aIS
    ((fun p => inner Real (v : E3) (D (f p))) ''
      {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (v : E3) (D (f q))) p = 0})
  eYG : tree.a4M
theorem zNb
    (f : S2 -> E3) (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    Nonempty (ama f) := by
  classical
  obtain ⟨v, D, hDc, hDf, hfinite, aFj, hinj, _, aM4⟩ :=
    zVq f hf (ε := 1) (by norm_num)
  let h : S2 -> Real := fun p => inner Real (v : E3) (D (f p))
  have hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h :=
    (innerSL Real (v : E3)).contMDiff.comp hDf.contMDiff
  have hC : {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}.Finite :=
    hfinite.subset (fun p hp => (aFj p).mp hp)
  have aDj : InjOn h {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0} := by
    intro p hp q hq heq
    exact hinj ((aFj p).mp hp) ((aFj q).mp hq) heq
  obtain ⟨A, hA, l7, _, zVr⟩ :=
    zIt hh hC aDj
  have hreg : ∀ c ∈ hA.toFinset, ∀ p, h p = c ->
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0 := by
    simpa only [hA.mem_toFinset] using l7
  have hdisj : Disjoint (hA.toFinset : Set Real)
      (h '' {p | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}) := by
    apply Set.disjoint_left.mpr
    rintro k hk ⟨p, hp, hpk⟩
    exact hreg k hk p hpk hp
  obtain ⟨tree, cLc, adJ⟩ := zVh hDf
    (mem_sphere_zero_iff_norm.mp v.property) hA.toFinset hreg _
      (hC.image h).isCompact hdisj
  refine ⟨{
    v := v
    D := D
    cDk := hDc
    embedding := hDf
    mrY := hC
    mrZ := aDj
    coordinates := aM4
    cuts := hA.toFinset
    regular := hreg
    j6K := ?_
    tree := tree
    j6J := cLc
    eYG := adJ
  }⟩
  simpa only [hA.coe_toFinset] using zVr
namespace ama
variable {f : S2 -> E3} (M : ama f)
theorem zVs {g : S2 -> E3} (hg : g ∈ M.tree.leaves) :
    ∃ b ∈ (M.cuts : Set Real)ᶜ,
      range (fun q => inner Real (M.v : E3) (g q)) ⊆
        connectedComponentIn (M.cuts : Set Real)ᶜ b ∧
      IsConnected (connectedComponentIn (M.cuts : Set Real)ᶜ b) ∧
      {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0 ∧
        inner Real (M.v : E3) (M.D (f p)) ∈
          connectedComponentIn (M.cuts : Set Real)ᶜ b}.Subsingleton := by
  exact M.tree.zVo hg M.j6K
end ama
end Poincare.Manifold.kG
end
end
section
open Set Metric Geometry unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem j3.abu5
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qe F)
    (hFne : F.Nonempty) (j8 : Y ∩ frontier K = F)
    (g : V2 → X) (hg : Qg g D) (hgY : MapsTo g D Y)
    {S : Set (Set V2)} (hS : S.Finite) (hne : S.Nonempty)
    (am5 : ∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon V2 (n + 3),
      Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s)
    (hdisj : S.PairwiseDisjoint id) (hcover : D ∩ g ⁻¹' F = ⋃ s ∈ S, s)
    (hsub : ∀ s ∈ S, s ⊆ interior D) :
    ∃ (s : Set V2) (f : C(D, Y)) (rim : C(Q, F)), s ∈ S ∧
      (∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (rim u : X)) ∧
      (∀ x : D, (f x : X) ∈ F ↔ (x : V2) ∈ Q) ∧
      (rim.Nullhomotopic → ∃ g' : V2 → X,
        Qg g' D ∧ MapsTo g' D Y ∧ EqOn g' g (frontier D) ∧
        D ∩ g' ⁻¹' F = ⋃ t ∈ S \ {s}, t ∧
        (S \ {s}).Finite ∧ (S \ {s}).PairwiseDisjoint id ∧
        (S \ {s}).ncard < S.ncard) := by
  obtain ⟨s, B, a, d, hs, hball, hBD, _, _, hd, hval, _, himage,
    _, lW, hinter, _, ad6⟩ :=
    abvo hS hne am5 hdisj hsub
  have bhB : frontier D = Q := frontier_closedBall _ one_ne_zero
  rw [bhB] at lW
  have dhm (x : D) : (a x : V2) ∈ s ↔ (x : V2) ∈ Q := by
    rw [← hval]
    exact lW x
  have haD (x : D) : (a x : V2) ∈ D := interior_subset (hBD (a x).property)
  have hga : Qf (fun x : D => g (a x)) :=
    hg.comp_continuous (continuous_subtype_val.comp a.continuous) haD
  have kZ (x : D) : g (a x) ∈ F ↔ (x : V2) ∈ Q := by
    constructor
    · intro hx
      exact (dhm x).mp (hinter.subset ⟨(a x).property, hcover.subset ⟨haD x, hx⟩⟩)
    · intro hx
      exact (hcover.superset (hinter.superset ((dhm x).mpr hx)).2).2
  let f : C(D, Y) := ⟨fun x => ⟨g (a x), hgY (haD x)⟩, hga.subtype_mk _⟩
  let rim : C(Q, F) :=
    ⟨fun u => ⟨g (a ⟨u, sphere_subset_closedBall u.property⟩),
      (kZ ⟨u, sphere_subset_closedBall u.property⟩).mpr u.property⟩,
      (hga.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  refine ⟨s, f, rim, hs, fun _ => rfl, kZ, ?_⟩
  intro aag
  obtain ⟨U, hU, hFU, hUY, G, cth, _, aoQ⟩ :=
    hK.m0Z hY hF hFne j8
  have hsU : MapsTo g s U := by
    intro x hx
    exact hFU (hcover.superset (mem_iUnion₂.mpr ⟨s, hs, hx⟩)).2
  have hclosed : ∀ t ∈ S, IsClosed t := by
    intro t ht
    obtain ⟨n, p, _, _, hpb⟩ := am5 t ht
    exact hpb ▸ p.bJ6.isClosed
  obtain ⟨W, hW, hsW, hWD, hgWU, m00⟩ :=
    abuK hg hU (hsub s hs) hsU hS hs hclosed hdisj
  obtain ⟨k, hk, l3k, hkW, fub, hcompact, _, cW⟩ := ad6 W hW hsW
  obtain ⟨c, _, hc, b7N, hrange, oW, cJf, _, _⟩ :=
    abuU a hball.1 dhm k hk l3k fub
  have hcW (z : Q × I) : c z ∈ W := by
    have hz : c z ∈ _root_.Set.range k := hrange.subset (mem_range_self z)
    obtain ⟨w, hw⟩ := hz
    exact hw ▸ hkW w
  have hED : B ∪ _root_.Set.range c ⊆ interior D := by
    rintro x (hx | ⟨z, rfl⟩)
    · exact hBD hx
    · exact hWD (hcW z)
  have dG5 : IsClosed (B ∪ _root_.Set.range c) := by
    rw [hrange]
    exact hcompact.isClosed
  have fwN : frontier (B ∪ _root_.Set.range c) ⊆ _root_.Set.range (fun u : Q => c (u, 1)) := by
    rw [hrange, oW]
    exact cW
  have abvs : (B ∪ _root_.Set.range c) ∩ (⋃ t ∈ S, t) = s :=
    abuL hinter m00 subset_union_left (by
      rintro x (hx | ⟨z, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr (hcW z))
  obtain ⟨g', hg', e3R, _, iR1, _, aHl, hfinite, hpair, _, aRe⟩ :=
    abuW hUY G cth aoQ hg hgY a c hc.injective
      b7N cJf dG5 hED fwN (fun z => hgWU (hcW z)) hS hdisj hs
      hball.1 abvs hcover rim (fun _ => rfl) aag
  exact ⟨g', hg', e3R, iR1, aHl, hfinite, hpair, aRe⟩
end PoincareMT.aY
end
section
open Set Metric Geometry unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
theorem j3.abC8
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {K Y F : Set X}
    (hK : j3 e K) (hY : IsOpen Y) (hF : Qe F)
    (hne : F.Nonempty) (j8 : Y ∩ frontier K = F)
    (gamma : C(Q, F)) (f : C(D, Y))
    (hf : ∀ u : Q, (f ⟨u, sphere_subset_closedBall u.property⟩ : X) = (gamma u : X)) :
    ∃ (q : V2 → X) (d : C(D, Y)) (A : C(I × Q, Y)) (T : C(I × D, Y)),
      e5 e q D ∧ MapsTo q D Y ∧
      (∀ x ∈ D, (3 / 4 : ℝ) ≤ ‖x‖ → q x ∈ interior K) ∧
      (∀ u : Q, (A (0, u) : X) = (gamma u : X)) ∧
      (∀ u : Q, A (1, u) = d ⟨u, sphere_subset_closedBall u.property⟩) ∧
      (∀ (t : I) (u : Q), 0 < (t : ℝ) → (A (t, u) : X) ∈ interior K) ∧
      (∀ x : D, T (0, x) = d x) ∧
      (∀ x : D, (T (1, x) : X) = q x) ∧
      ∀ (t : I) (x : D), (3 / 4 : ℝ) ≤ ‖(x : V2)‖ →
        (T (t, x) : X) ∈ interior K := by
  obtain ⟨H, d, _, _, _, _, eey, A, hA0, hA1, egD⟩ :=
    hK.abvE hY hF hne j8 gamma f hf
  obtain ⟨q, hq, hqY, T, hT0, hT1, aX6⟩ :=
    abC9 e hK.compatible hK.cover
      hY isOpen_interior d eey
  refine ⟨q, d, A, T, hq, hqY, ?_, hA0, hA1, egD, hT0, hT1, aX6⟩
  intro x hx hnorm
  rw [← hT1 ⟨x, hx⟩]
  exact aX6 1 ⟨x, hx⟩ hnorm
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem reU
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} {R K P : Set X}
    (hR : j3 e R) (beF : IsConnected R) (j6 : bKn R)
    (hK : j3 e K) (hKc : Qe K) (a89 : IsConnected K) (hKR : K ⊆ R)
    (S : κ → Set X) (hS : ∀ i, Nonempty (oG e (S i)))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (aVG : ∀ i, S i ⊆ interior R)
    (cW : frontier K = frontier R ∪ ⋃ i, S i)
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' (⋃ i, S i))
    (hBP : frontier R ⊆ P)
    (aHb : (Subtype.val : R → X) ⁻¹' P ⊆
      interior ((Subtype.val : R → X) ⁻¹' K)) :
    ∃ (L : Set X) (n : ℕ) (pick : Fin n ↪ κ), 0 < n ∧ n ≤ Nat.card κ ∧
      Qe L ∧ IsConnected L ∧ K ⊆ L ∧ L ⊆ R ∧ j3 e L ∧
      frontier L = frontier R ∪ ⋃ i, S (pick i) ∧
      frontier ((Subtype.val : R → X) ⁻¹' L) =
        (Subtype.val : R → X) ⁻¹' (⋃ i, S (pick i)) ∧
      IsConnected (((Subtype.val : R → X) ⁻¹' L)ᶜ) ∧
      (Subtype.val : R → X) ⁻¹' P ⊆ interior ((Subtype.val : R → X) ⁻¹' L) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨L, J, hJ, hLc, bQU, hKL, hLR, hL, dGN, m1B, hcompl, aas⟩ :=
    abxb hR beF j6 hK hKc a89 hKR S hS
      hdisjoint aVG cW hrel (fun _ hx => aHb (hBP hx))
  let n := Fintype.card J
  let index : Fin n ≃ J := (Fintype.equivFin J).symm
  let pick : Fin n ↪ κ :=
    ⟨fun i => (index i).val, fun _ _ h => index.injective (Subtype.ext h)⟩
  have hn : 0 < n := by
    obtain ⟨j, hj⟩ := hJ
    exact Fintype.card_pos_iff.mpr ⟨⟨j, hj⟩⟩
  have hbound : n ≤ Nat.card κ := by
    simpa only [n, Fintype.card_coe, Nat.card_eq_fintype_card] using J.card_le_univ
  have hunion : (⋃ i, S (pick i)) = ⋃ j ∈ J, S j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨(index i).val, (index i).property, hi⟩
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      refine mem_iUnion.mpr ⟨index.symm ⟨j, hj⟩, ?_⟩
      change x ∈ S (index (index.symm ⟨j, hj⟩)).val
      simpa only [index.apply_symm_apply] using hxj
  refine ⟨L, n, pick, hn, hbound, hLc, bQU, hKL, hLR, hL, ?_, ?_, hcompl,
    aas P aHb⟩
  · rw [hunion]
    exact dGN
  · rw [hunion]
    exact m1B
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem oG.exists_mem_ne
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    (s : oG e S) (a : X) : ∃ x ∈ S, x ≠ a := by
  let u : sphere (0 : V3) 1 := ⟨fun _ => 1, by
    simp only [mem_sphere, dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_one]⟩
  let v : sphere (0 : V3) 1 := ⟨fun _ => -1, by
    simp only [mem_sphere, dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_neg, abs_one]⟩
  have huv : u ≠ v := by
    intro h
    have hc := congrFun (congrArg Subtype.val h) (0 : Fin 3)
    change (1 : ℝ) = -1 at hc
    norm_num at hc
  have hdiff : (s.parametrization u : X) ≠ (s.parametrization v : X) := by
    intro h
    exact huv (s.parametrization.injective (Subtype.ext h))
  by_cases hu : (s.parametrization u : X) = a
  · exact ⟨s.parametrization v, (s.parametrization v).property,
      fun hv => hdiff (hu.trans hv.symm)⟩
  · exact ⟨s.parametrization u, (s.parametrization u).property, hu⟩
theorem j3.abxd
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {L : Set X}
    (he : j3 e L) (hL : Qe L) (hconn : IsConnected L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    (S : Fin 2 → Set X) (aaW : ∀ i, oG e (S i))
    (hSL : ∀ i, S i ⊆ frontier L)
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (hzero : q 0 ∈ S 0) (hone : q 1 ∈ S 1)
    {B P O : Set X} (hB : IsClosed B) (hP : IsClosed P)
    (cW : frontier L = B ∪ (S 0 ∪ S 1)) (hBS : ∀ i, Disjoint B (S i))
    (aHb : Disjoint P (q '' I)) (hO : IsOpen O) (hqO : MapsTo q I O) :
    ∃ cpS bnq : Set X, Qe cpS ∧ IsConnected cpS ∧ L ⊆ cpS ∧
      cpS \ L ⊆ O \ P ∧ j3 e cpS ∧
      Nonempty (oG e bnq) ∧
      frontier cpS = B ∪ bnq ∧ Disjoint B bnq ∧
      ∃ V : Set X, IsOpen V ∧ P ⊆ V ∧ V ∩ cpS = V ∩ L := by
  classical
  let endpoint : Fin 2 → X := Fin.cases (q 0) (fun _ => q 1)
  choose x hxS aF3 using fun i => (aaW i).exists_mem_ne (endpoint i)
  have aNE (i : Fin 2) : IsClosed (S i) := (aaW i).dHK.1.isClosed
  have kms : Disjoint (S 0) (S 1) := hdisjoint (by decide)
  have hBL : B ⊆ L := fun _ hb =>
    he.closed.frontier_subset (cW.symm.subset (Or.inl hb))
  have hqB : Disjoint B (q '' I) := by
    apply disjoint_left.mpr
    rintro y hyB ⟨t, ht, rfl⟩
    by_cases ht0 : t = 0
    · subst t
      exact disjoint_left.mp (hBS 0) hyB hzero
    by_cases ht1 : t = 1
    · subst t
      exact disjoint_left.mp (hBS 1) hyB hone
    exact kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩ (hBL hyB)
  have reV (i : Fin 2) : x i ∉ q '' I := by
    rintro ⟨t, ht, htx⟩
    by_cases ht0 : t = 0
    · subst t
      fin_cases i
      · exact aF3 0 htx.symm
      · exact disjoint_left.mp kms hzero (htx.symm ▸ hxS 1)
    by_cases ht1 : t = 1
    · subst t
      fin_cases i
      · exact disjoint_left.mp kms (htx.symm ▸ hxS 0) hone
      · exact aF3 1 htx.symm
    apply kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
    rw [htx]
    exact he.closed.frontier_subset (hSL i (hxS i))
  let bad : Set X := (P ∪ B) ∪ {x 0, x 1}
  have hbad : IsClosed bad :=
    (hP.union hB).union (((finite_singleton (x 1)).insert (x 0)).isClosed)
  let W : Set X := O ∩ badᶜ
  have hW : IsOpen W := hO.inter hbad.isOpen_compl
  have hqW : MapsTo q I W := by
    intro t ht
    refine ⟨hqO ht, ?_⟩
    rintro ((htP | htB) | abxe)
    · exact disjoint_left.mp aHb htP (mem_image_of_mem q ht)
    · exact disjoint_left.mp hqB htB (mem_image_of_mem q ht)
    · rcases mem_insert_iff.mp abxe with ht0 | ht1
      · exact reV 0 ⟨t, ht, ht0⟩
      · exact reV 1 ⟨t, ht, mem_singleton_iff.mp ht1⟩
  have hBW : Disjoint B W := by
    apply disjoint_left.mpr
    exact fun _ hb hw => hw.2 (Or.inl (Or.inr hb))
  have hout (i : Fin 2) : (S i \ W).Nonempty := by
    refine ⟨x i, hxS i, ?_⟩
    intro hxW
    apply hxW.2
    apply Or.inr
    fin_cases i
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_singleton _)
  let U : Fin 2 → Set X := Fin.cases (B ∪ S 1)ᶜ (fun _ => (B ∪ S 0)ᶜ)
  have hU (i : Fin 2) : IsOpen (U i) := by
    fin_cases i
    · exact (hB.union (aNE 1)).isOpen_compl
    · exact (hB.union (aNE 0)).isOpen_compl
  have hU0 : q 0 ∈ U 0 := by
    rintro (hb | hs)
    · exact disjoint_left.mp (hBS 0) hb hzero
    · exact disjoint_left.mp kms hzero hs
  have hU1 : q 1 ∈ U 1 := by
    rintro (hb | hs)
    · exact disjoint_left.mp (hBS 1) hb hone
    · exact disjoint_left.mp kms hs hone
  have hUS (i : Fin 2) : U i ∩ frontier L ⊆ S i := by
    intro y hy
    rcases cW.subset hy.2 with hb | hs0 | hs1
    · fin_cases i
      · exact False.elim (hy.1 (Or.inl hb))
      · exact False.elim (hy.1 (Or.inl hb))
    · fin_cases i
      · exact hs0
      · exact False.elim (hy.1 (Or.inr hs0))
    · fin_cases i
      · exact False.elim (hy.1 (Or.inr hs1))
      · exact hs1
  obtain ⟨R, bnq, hRc, beF, hRW, _, hnew, a4l, hfr, hdisj, hinter⟩ :=
    he.abxf hL hq hqi kZ S aaW hSL hdisjoint
      hzero hone cW hBS hW hqW hBW hout U hU hU0 hU1 hUS
  refine ⟨L ∪ R, bnq, hL.union hRc, IsConnected.union hinter hconn beF,
    subset_union_left, ?_, hnew, a4l, hfr, hdisj, Rᶜ, hRc.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro y ⟨hyL | hyR, aZ5⟩
    · exact False.elim (aZ5 hyL)
    · exact ⟨(hRW hyR).1, fun hyP => (hRW hyR).2 (Or.inl (Or.inl hyP))⟩
  · intro y hyP hyR
    exact (hRW hyR).2 (Or.inl (Or.inl hyP))
  · simp only [inter_union_distrib_left, compl_inter_self, union_empty]
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
def aP8 (i : Fin D.length) :
    dZe step R
      (j (D.center ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩)) :=
  D.box ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩
omit [FiniteDimensional ℝ V] in
theorem fvQ {N : ℕ} (hcard : ∀ a ∈ K.faces, a.card ≤ N)
    {a : Finset V} (ha : a ∈ D.source.faces) : a.card ≤ N := by
  obtain ⟨b, hb, hab⟩ := D.subdivision.bDU a ha
  have hspan : (a : Set V) ⊆ affineSpan ℝ (b : Set V) := by
    intro x hx
    exact convexHull_subset_affineSpan (b : Set V) (hab (subset_convexHull ℝ _ hx))
  exact ((D.source.indep ha).card_le_card_of_subset_affineSpan hspan).trans (hcard b hb)
theorem abfb
    {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : step.projection (step.inclusion ((D.states D.length).map x)) =
      step.projection (step.inclusion ((D.states D.length).map y))) :
    ∃ (i : Fin D.length) (x' y' : V) (old : (D.prior i.val).faces) (a b : Finset V3),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ convexHull ℝ (D.face i : Set V) ∧ x' ∉ (D.prior i.val).space ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V)) ∧
      a ∈ (D.motions i).aJV.faces ∧ a ∉ (D.motions i).aH3.faces ∧
      b ∈ ((D.motions i).targets old).faces ∧
      (D.aP8 i).upper ((D.states D.length).map x') ∈ intrinsicInterior ℝ
        (convexHull ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3))) ∧
      (D.aP8 i).lower (step.projection (step.inclusion ((D.states D.length).map y'))) ∈
        intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      a.card ≤ (D.face i).card ∧ b.card ≤ old.val.card ∧
      affineSpan ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = ⊤ ∧
      Module.finrank ℝ ((affineSpan ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + 3 = (a.card - 1) + (b.card - 1) := by
  have n8 (i : Fin D.length) : D.face i ∈ D.source.faces :=
    (D.cMC.subset ⟨i, rfl⟩).1
  have hzero : InjOn ((step.projection ∘ step.inclusion) ∘ (D.states 0).map)
      (D.prior 0).space := by
    rw [D.initial, D.lJL]
    intro u hu v hv huv
    exact D.mWd u hu v (D.subdivision.aaN.subset
      (SimplicialComplex.zV D.iTU hv)) huv
  have aeG (i : Fin D.length) : (D.aP8 i).neighborhood ⊆
      (D.aP8 i).upper.source ∩ (D.aP8 i).upper ⁻¹' (D.aP8 i).support.space :=
    fun z hz ↦ ⟨hz.1, show (D.aP8 i).upper z ∈ (D.aP8 i).support.space from
      interior_subset ((D.aP8 i).iTW hz).2⟩
  have h := step.abfa D.a9B D.face n8
    D.prior (fun k _ ↦ D.fvU k) (congrArg SimplicialComplex.space D.q7n)
    D.fkX (fun i ↦ (D.aP8 i).upper) (fun i ↦ (D.aP8 i).lower)
    (fun i ↦ (D.aP8 i).support) (fun i ↦ (D.aP8 i).fuQ)
    (fun i ↦ (D.aP8 i).gVc) (fun i ↦ (D.aP8 i).kj6)
    (fun i ↦ (D.aP8 i).finite_support) (fun i ↦ (D.aP8 i).aTZ)
    (fun a ↦ (D.box a).neighborhood) aeG
    (fun a ↦ (D.box a).q7o) D.states D.motions D.transition D.stable hzero
    (D.subdivision.aaN.symm.subset hx) (D.subdivision.aaN.symm.subset hy) hne hxy
  simpa only [Module.finrank_fin_fun] using h
end a9E
end Geometry.aaU
end
section
open Set
namespace PoincareMT.aY.dO.Annuli
theorem abbo
    {E Y X : Type*} [Qb E] [Qb Y]
    [Qb X] [T2Space X]
    {f : E → X} {g : Y → X} {S U : Set E} {T V : Set Y}
    (hS : Qe S) (hT : Qe T) (hUS : U ⊆ S) (hVT : V ⊆ T)
    (hU : IsOpen ((Subtype.val : S → E) ⁻¹' U))
    (hV : IsOpen ((Subtype.val : T → Y) ⁻¹' V))
    (hf : Qg f S) (hg : Qg g T)
    (H : U ≃ₜ V) (aas : ∀ x : U, g (H x) = f x)
    {z : X} (b0H : ∀ x ∈ S, f x = z → x ∈ U)
    (hfnew : ∀ x ∈ T, g x = z → x ∈ V)
    (W0 : Set X) (hW0 : IsOpen W0) (hzW0 : z ∈ W0) :
    ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ W ⊆ W0 ∧
      (∀ x ∈ S, f x ∈ W → x ∈ U) ∧
      (∀ x ∈ T, g x ∈ W → x ∈ V) ∧ g '' T ∩ W = f '' S ∩ W := by
  have mTR : IsClosed (f '' (S \ U)) :=
    ((q5j hS hU).image_of_continuousOn
      (hf.mono sdiff_subset)).isClosed
  have mTS : IsClosed (g '' (T \ V)) :=
    ((q5j hT hV).image_of_continuousOn
      (hg.mono sdiff_subset)).isClosed
  let W := W0 ∩ (f '' (S \ U) ∪ g '' (T \ V))ᶜ
  have gUL (x : E) (hx : x ∈ S) (hxW : f x ∈ W) : x ∈ U := by
    by_contra hn
    exact hxW.2 (Or.inl ⟨x, ⟨hx, hn⟩, rfl⟩)
  have e2S (x : Y) (hx : x ∈ T) (hxW : g x ∈ W) : x ∈ V := by
    by_contra hn
    exact hxW.2 (Or.inr ⟨x, ⟨hx, hn⟩, rfl⟩)
  refine ⟨W, hW0.inter (mTR.union mTS).isOpen_compl,
    ⟨hzW0, ?_⟩, inter_subset_left, gUL, e2S, ?_⟩
  · rintro (⟨x, ⟨hx, hn⟩, hxz⟩ | ⟨x, ⟨hx, hn⟩, hxz⟩)
    · exact hn (b0H x hx hxz)
    · exact hn (hfnew x hx hxz)
  · ext w
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      let a := H.symm ⟨x, e2S x hx hw⟩
      have ha : f a = g x := by
        rw [← aas a]
        exact congrArg (fun y : V ↦ g y) (H.apply_symm_apply ⟨x, e2S x hx hw⟩)
      exact ⟨⟨a, hUS a.property, ha⟩, hw⟩
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      let a : U := ⟨x, gUL x hx hw⟩
      exact ⟨⟨H a, hVT (H a).property, aas a⟩, hw⟩
theorem abbn
    {E X : Type*} {f : E → X} {S U : Set E}
    (p : aac f S → aac f S)
    (hunique : ∀ (x : aac f S) (y : E), y ∈ S →
      f x = f y → (x : E) ≠ y → y = (p x : E))
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hab : f a = f b) (hne : a ≠ b)
    (haU : a ∈ U) (hbU : b ∈ U) : S ∩ f ⁻¹' {f a} ⊆ U := by
  let aG : aac f S := ⟨a, ha, b, hb, hab, hne⟩
  intro z hz
  by_cases hza : z = a
  · exact hza ▸ haU
  · have hzb : z = b := (hunique aG z hz.1 hz.2.symm (Ne.symm hza)).trans
      (hunique aG b hb hab hne).symm
    exact hzb ▸ hbU
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
variable {E X : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E] {f : E → X} {S : Set E}
theorem asJ.mUl
    (M : asJ f S)
    (i : M.Index) (hself : M.mate i = i)
    {Y : Type*} [Qc Y] [Qd ℝ Y]
    (F : X → Y) (hF : fF (F ∘ f) (M.pieces i))
    (hFi : InjOn F (f '' M.pieces i)) :
    ∃ (N : ℕ) (Q : Polygon Y (N + 3)), Function.Injective Q ∧
      Q.vH ∧ Q.boundary ℝ = (F ∘ f) '' M.pieces i := by
  obtain ⟨a, b, U, V, alpha, beta, _, _, _, hcover, _, aal, _, _, _, _, _, _, _,
    abD, himage, _⟩ := M.mUm i hself
  obtain ⟨l, hl, bfw⟩ := aal
  have hU : U ⊆ M.pieces i := subset_union_left.trans hcover.subset
  have f9l : MapsTo l (Icc (0 : ℝ) 1) (M.pieces i) := by
    intro t ht
    rw [← bfw ⟨t, ht⟩]
    exact hU (alpha ⟨t, ht⟩).property
  have iMA : fF ((F ∘ f) ∘ l) (Icc (0 : ℝ) 1) :=
    hF.comp hl f9l
  have mUn : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ((F ∘ f) ∘ l) x = ((F ∘ f) ∘ l) y ↔
        x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
    intro x hx y hy
    have mUo : F (f (l x)) = F (f (l y)) ↔ f (l x) = f (l y) :=
      ⟨fun h => hFi (mem_image_of_mem f (f9l hx))
        (mem_image_of_mem f (f9l hy)) h, congrArg F⟩
    change F (f (l x)) = F (f (l y)) ↔ _
    rw [mUo, ← bfw ⟨x, hx⟩, ← bfw ⟨y, hy⟩, abD]
    simp only [Subtype.ext_iff]
    rfl
  obtain ⟨N, Q, hQi, hQs, hQb⟩ := mD5 iMA mUn
  refine ⟨N, Q, hQi, hQs, hQb.trans ?_⟩
  have e2Y : l '' Icc (0 : ℝ) 1 = U := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← bfw ⟨t, ht⟩]
      exact (alpha ⟨t, ht⟩).property
    · intro hx
      refine ⟨alpha.symm ⟨x, hx⟩, (alpha.symm ⟨x, hx⟩).property, ?_⟩
      rw [← bfw, alpha.apply_symm_apply]
  rw [image_comp (F ∘ f) l, e2Y, image_comp F f, himage, image_comp F f]
theorem asJ.ehY
    (M : asJ f S) (i : M.Index) (hne : M.mate i ≠ i) :
    InjOn f (M.pieces i) := by
  intro x hx y hy hxy
  by_contra hne'
  have hxG := M.space.symm.subset (M.aDw i hx)
  have heq := M.unique ⟨x, hxG⟩ y (M.e2O i hy) hne' hxy
  have hym : y ∈ M.pieces (M.mate i) := heq.symm ▸
    (M.bU3 i ⟨x, hxG⟩).mp hx
  exact disjoint_left.mp (M.disjoint hne) hym hy
theorem asJ.abc2
    (M : asJ f S) (i : M.Index)
    {F : Type*} [Qc F] [Qd ℝ F]
    (g : X → F) (hg : fF (g ∘ f) (M.pieces i))
    (hgi : InjOn g (f '' M.pieces i)) :
    ∃ (n : ℕ) (P : Polygon F (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (g ∘ f) '' M.pieces i := by
  classical
  by_cases hself : M.mate i = i
  · exact M.mUl i hself g hg hgi
  · exact (M.polygon i).brO (M.model i).2.1 (M.model i).1
      hg Subset.rfl (fun _ hx _ hy hxy ↦ M.ehY i hself hx hy
        (hgi (mem_image_of_mem f hx) (mem_image_of_mem f hy) hxy))
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem anM.abif
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hi : old.mate i ≠ i)
    {n : ℕ} (P : Polygon V2 (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    (hQ : Disjoint (old.pieces i) Q2) :
    ∃ (a : Q2 ≃ₜ old.pieces i) (b : Q2 ≃ₜ old.pieces (old.mate i)) (circle : V2 → X),
      a.f8 ∧ b.f8 ∧
      (∀ u : Q2, ∃ hx : (a u : V2) ∈ aac f D2,
        (b u : V2) = (old.ae4 ⟨a u, hx⟩ : V2)) ∧
      IsEmbedding (fun u : Q2 ↦ circle u) ∧ e5 e circle Q2 ∧
      (∀ u : Q2, circle u = f (a u) ∧ circle u = f (b u)) ∧
      circle '' Q2 = f '' old.pieces i ∧ MapsTo circle Q2 (interior R) ∧
      ∀ x ∈ D2, f x ∈ circle '' Q2 ↔ x ∈ old.pieces i ∪ old.pieces (old.mate i) := by
  obtain ⟨a0, ha0, _, _⟩ := kia P hP hPi
  let a : Q2 ≃ₜ old.pieces i := a0.trans (Homeomorph.setCongr hPs)
  have ha : a.f8 := by
    obtain ⟨l, hl, bfw⟩ := ha0
    exact ⟨l, hl, bfw⟩
  obtain ⟨l, hl, bfw⟩ := ha
  have e2Y : l '' Q2 = old.pieces i := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← bfw ⟨u, hu⟩]
      exact (a ⟨u, hu⟩).property
    · intro hx
      refine ⟨a.symm ⟨x, hx⟩, (a.symm ⟨x, hx⟩).property, ?_⟩
      rw [← bfw, a.apply_symm_apply]
  obtain ⟨K, hK, hKs⟩ := hl.a9z
  have hKi : K.space = old.pieces i := hKs.trans e2Y
  let d := old.ae4.aqz (old.aDw i)
    (old.aDw (old.mate i)) (old.iR4 i)
  have hd : d.f8 := old.dI9.aqz (old.aDw i)
    (old.aDw (old.mate i)) (old.iR4 i) K hK hKi
  let b := a.trans d
  have hb : b.f8 := (show a.f8 from ⟨l, hl, bfw⟩).trans hd
  let circle := f ∘ l
  have azf (u : Q2) : circle u = f (a u) := congrArg f (bfw u).symm
  have abig (u : Q2) : circle u = f (b u) :=
    (azf u).trans (old.cMq ⟨a u, old.aDw i (a u).property⟩).symm
  have hlD : MapsTo l Q2 D2 := fun x hx ↦
    (old.aDw i (e2Y.subset ⟨x, hx, rfl⟩)).1
  have apZ : e5 e circle Q2 := by
    obtain ⟨J, hJ, hJs, hJa⟩ := hl
    have h := hf.afH J hJ
      (show fF l J.space from ⟨J, hJ, rfl, hJa⟩)
      (by simpa only [hJs] using hlD)
    simpa only [hJs] using h
  have hci : Function.Injective (fun u : Q2 ↦ circle u) := by
    intro u v huv
    exact a.injective (Subtype.ext ((old.ehY i hi)
      (a u).property (a v).property ((azf u).symm.trans (huv.trans (azf v)))))
  have himage : circle '' Q2 = f '' old.pieces i := by
    rw [← e2Y, ← image_comp]
  have lU : MapsTo circle Q2 (interior R) := by
    intro u hu
    rw [azf ⟨u, hu⟩]
    have hx := old.aDw i (a ⟨u, hu⟩).property
    have hfR := hin hx.1
    have hn : f (a ⟨u, hu⟩) ∉ frontier R := fun h ↦
      disjoint_left.mp hQ (a ⟨u, hu⟩).property ((cW _ hx.1).mp h)
    by_contra hni
    exact hn ⟨subset_closure hfR, hni⟩
  refine ⟨a, b, circle, ⟨l, hl, bfw⟩, hb,
    fun u ↦ ⟨old.aDw i (a u).property, rfl⟩,
    (apZ.continuousOn.domRestrict.isClosedEmbedding hci).isEmbedding,
    apZ, fun u ↦ ⟨azf u, abig u⟩, himage, lU, ?_⟩
  intro x hx
  rw [himage]
  exact old.cES i x hx
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem bnA.mX7
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f g : V2 → X} {R : Set X}
    {K : Set V2} {j : K → V2}
    (facts : bnA f g K j) (old : anM e f R)
    (hf : Qg f D2) (hg : Qg g D2)
    (hPL : ∃ J : V2 → V2, fF J K ∧ ∀ x : K, J x = j x)
    (H : dhr f g K j)
    (oL : ∀ i, old.pieces i ⊆ K ∨ Disjoint (old.pieces i) K)
    (i : old.Index) (hiQ : Disjoint (old.pieces i) Q2) (hiK : ¬ old.pieces i ⊆ K) :
    Nonempty (anM e g R) ∧
      aQS g D2 Q2 ≤ aQS f D2 Q2 ∧
      aTY g D2 Q2 < aTY f D2 Q2 := by
  let : Finite old.Index := old.finiteIndex
  have hK : Qe K := by obtain ⟨J, hJ, _⟩ := hPL; exact hJ.isCompact
  have mD := H.abkB facts hf hg old.ae4 old.dub old.crossings
  refine ⟨facts.mYa old hK hPL oL mD, ?_⟩
  exact q5k old.pieces old.mate old.ae4
    rfl old.cover old.compact old.connected old.disjoint
    (fun x => (old.cMq x).symm) (fun x => Ne.symm (old.dg7 x))
    old.dub old.bU3 facts.bur oL j facts.injective
    facts.continuous facts.fu7 facts.boundary i hiQ hiK
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry Topology wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "Ann" => m9 1 (1 / 8 : ℝ)
theorem aa3F
    {T : Set V3} (c : Ann ≃ₜ T) (hc : c.f8)
    (j : V2 → V3) (hj : fF j D2) (hi : InjOn j D2)
    (rim : C(Q2, T)) (hjb : ∀ x : Q2, j x = (rim x : V3))
    (anv : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map rim.continuous)) ≠ 1)
    (ahb : ∀ x : Q2,
      depth 1 (c.symm (rim x)) ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8 : ℝ)) :
    ∃ (n : ℕ) (P : Polygon P2 (n + 3)), P.vH ∧
      Function.Injective P ∧
      P.boundary ℝ = (fun x : Q2 ↦ (c.symm (rim x) : P2)) '' univ ∧
      b7U c (P.boundary ℝ) = j '' Q2 ∧
      _root_.dO.aeD 1 (1 / 8 : ℝ) ⊆ P.inside ∧
      closure P.inside ⊆ interior (_root_.dO.aeD 1 (-(1 / 8 : ℝ))) := by
  have mSo := hj
  obtain ⟨K, hK, hKs, _⟩ := mSo
  let QK := K.aVZ D2
  have hQK : QK.faces.Finite := K.a8i D2 hK
  have iR7 : QK.space = Q2 := by
    change (K.aVZ D2).space = Q2
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs,
      frontier_closedBall _ one_ne_zero]
  have hjQ : fF j Q2 := by
    rw [← iR7]
    apply hj.restrict QK hQK
    exact iR7.subset.trans sphere_subset_closedBall
  have hjT : MapsTo j Q2 T := by
    intro x hx
    rw [hjb ⟨x, hx⟩]
    exact (rim ⟨x, hx⟩).property
  obtain ⟨k, hk, hkv⟩ := hc.symm
  have hki : InjOn k T := by
    intro x hx y hy hxy
    have hh : c.symm ⟨x, hx⟩ = c.symm ⟨y, hy⟩ := Subtype.ext
      ((hkv ⟨x, hx⟩).trans (hxy.trans (hkv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.symm.injective hh)
  have hcomp := hk.comp hjQ hjT
  have iR8 : InjOn (k ∘ j) Q2 := hki.comp (hi.mono sphere_subset_closedBall) hjT
  have hval (x : Q2) : (k ∘ j) x = (c.symm (rim x) : P2) := by
    change k (j x) = _
    rw [hjb x]
    exact (hkv (rim x)).symm
  obtain ⟨n, P, hPi, hP, hPb⟩ := aK2.brO
    a7i fvl hcomp
    (by rw [bD9])
    (by simpa only [bD9] using iR8)
  rw [bD9] at hPb
  have aZv : P.boundary ℝ =
      (fun x : Q2 ↦ (c.symm (rim x) : P2)) '' univ := by
    rw [hPb]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, mem_univ _, (hval ⟨x, hx⟩).symm⟩
    · rintro ⟨x, _, rfl⟩
      exact ⟨x, x.property, hval x⟩
  have aeF : b7U c (P.boundary ℝ) = j '' Q2 := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨x, hx, hxp⟩ := hPb.subset hp
      have heq : p = c.symm (rim ⟨x, hx⟩) :=
        Subtype.ext (hxp.symm.trans (hval ⟨x, hx⟩))
      refine ⟨x, hx, ?_⟩
      change j x = (c p : V3)
      rw [heq, c.apply_symm_apply]
      exact hjb ⟨x, hx⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨c.symm (rim ⟨x, hx⟩), ?_, ?_⟩
      · exact aZv.symm ▸ mem_image_of_mem _ (mem_univ (⟨x, hx⟩ : Q2))
      · change (c (c.symm (rim ⟨x, hx⟩)) : V3) = j x
        rw [c.apply_symm_apply]
        exact (hjb ⟨x, hx⟩).symm
  let gamma : C(Q2, Ann) := ⟨fun x ↦ c.symm (rim x), c.symm.continuous.comp rim.continuous⟩
  have kN : ∀ x : Q2, (gamma x : P2) ∈ P.boundary ℝ := by
    intro x
    rw [aZv]
    exact ⟨x, mem_univ _, rfl⟩
  have iR9 : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1 := by
    intro h
    apply anv
    apply (c.symm.kis (acZ.map rim.continuous)).mp
    exact h
  have hstrict : ∀ p ∈ P.boundary ℝ,
      -(1 / 8 : ℝ) < depth 1 p ∧ depth 1 p < (1 / 8 : ℝ) := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := aZv.subset hp
    exact ahb x
  obtain ⟨hinner, o9⟩ := kit
    P hP hPi hstrict gamma kN iR9
  exact ⟨n, P, hP, hPi, aZv, aeF, hinner, o9⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aa7v
    {X ι : Type*} [Qb X] [T2Space X]
    (e : ι → Qa X V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    {f : V2 → X} {Z R : Set X} {base : Z}
    {H : Subgroup (FundamentalGroup Z base)} [H.Normal]
    (old : anM e f R) (hf : e5 e f D2)
    (rim : C(Q2, Z)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ H)
    (c : Bool → P2 → V2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {τ : C3 → X} (hτ : e5 e τ iG) (hτi : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hfR : MapsTo f D2 R) (hτR : MapsTo τ iG R)
    (f8S : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (iRF : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (a b : old.Index) (ha : old.pieces a = c false '' arm 0)
    (hb : old.pieces b = c true '' arm 0) :
    ∃ (g : V2 → X) (aWJ : C(Q2, Z)) (e2A : Path base (aWJ ajf)),
      e5 e g D2 ∧ MapsTo g D2 R ∧
      (∀ x : Q2, g x = (aWJ x : X)) ∧
      (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      e2A.auX (acZ.map aWJ.continuous) ∉ H ∧
      aQS g D2 Q2 < aQS f D2 Q2 ∧
      aTY g D2 Q2 ≤ aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  let : Finite old.Index := old.finiteIndex
  obtain ⟨D, P, g, rho, hg, kZ, jD, hout, hcount, hinterior, hgR, aa7w,
    _, atG⟩ := aa5k e lV hf rim
      fq aFh abY c apZ hci hcS hcQ hdisj hτ hτi kL h0 h1 hfZ hτZ
      hfR hτR f8S iRF old.pieces old.mate old.ae4 old.cover
      old.compact old.connected old.disjoint (fun x ↦ (old.cMq x).symm)
      (fun x ↦ Ne.symm (old.dg7 x)) old.dub old.bU3 a b ha hb
  obtain ⟨aWJ, e2A, bFu, alR⟩ := aa7x g hg.continuousOn
    (fun x hx ↦ (kZ x (sphere_subset_closedBall hx)).mpr hx) rho P.whisker jD
  obtain ⟨hU, hV⟩ := P.aa7y old hf.continuousOn hτ.continuousOn
    apZ hci hcS hcQ hdisj hτi kL h0 h1 hfZ a b ha hb
  refine ⟨g, aWJ, e2A, hg, hgR, bFu, kZ, aa7w,
    alR ▸ hout, hcount, hinterior, ?_⟩
  rcases atG with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hU
  · exact hV
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem aU6.mVk
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : aU6 e f R x y) (z : X) (hz : z ∈ C.chart.source) :
    z ∈ f '' aac f D2 ↔ z ∈ R ∧ C.chart z 0 = 0 ∧ C.chart z 1 = 0 := by
  have hpair : z ∈ f '' aac f D2 ↔ z ∈ f '' C.left ∧ z ∈ f '' C.right := by
    constructor
    · rintro ⟨a, ⟨ha, b, hb, hab, hne⟩, haz⟩
      have hbz : f b = z := hab.symm.trans haz
      have ha' := C.aS1.subset ⟨ha, by change f a ∈ C.chart.source; rwa [haz]⟩
      have hb' := C.aS1.subset ⟨hb, by change f b ∈ C.chart.source; rwa [hbz]⟩
      rcases ha' with haL | haR <;> rcases hb' with hbL | hbR
      · exact (hne (congrArg Subtype.val (C.brY.injective
          (a₁ := ⟨a, haL⟩) (a₂ := ⟨b, hbL⟩) hab))).elim
      · exact ⟨⟨a, haL, haz⟩, ⟨b, hbR, hbz⟩⟩
      · exact ⟨⟨b, hbL, hbz⟩, ⟨a, haR, haz⟩⟩
      · exact (hne (congrArg Subtype.val (C.brZ.injective
          (a₁ := ⟨a, haR⟩) (a₂ := ⟨b, hbR⟩) hab))).elim
    · rintro ⟨⟨a, ha, haz⟩, b, hb, hbz⟩
      refine ⟨a, ⟨C.b7Z ha, b, C.b70 hb, haz.trans hbz.symm, ?_⟩, haz⟩
      rintro rfl
      exact disjoint_left.mp C.disjoint ha hb
  rw [hpair, C.blR z hz, C.blS z hz]
  tauto
theorem anM.mVl
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (M : anM e f R) (hf : e5 e f D2)
    (i : M.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ O : Set X, IsOpen O ∧ f '' M.pieces i ⊆ O ∧ O ⊆ W ∧
      O ∩ (f '' aac f D2) = f '' M.pieces i := by
  classical
  have : Finite M.Index := M.finiteIndex
  let C : Set V2 := ⋃ j : {j : M.Index // j ≠ i ∧ j ≠ M.mate i}, M.pieces j.val
  have hCc : Qe C := isCompact_iUnion (fun j ↦ M.compact j.val)
  have hCD : C ⊆ D2 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (M.aDw j.val hj).1
  have hCf : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hf.continuousOn.mono hCD)).isClosed
  let O := W \ (f '' C)
  have hAO : f '' M.pieces i ⊆ O := by
    intro z hz
    refine ⟨hAW hz, ?_⟩
    rintro ⟨x, hx, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hxim := (M.cES i x (M.aDw j.val hj).1).mp
      (hxz.symm ▸ hz)
    exact hxim.elim (disjoint_left.mp (M.disjoint j.property.1) hj)
      (disjoint_left.mp (M.disjoint j.property.2) hj)
  refine ⟨O, hW.sdiff hCf, hAO, sdiff_subset, ?_⟩
  apply Subset.antisymm
  · rintro z ⟨hzO, x, hx, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M.cover.symm ▸ hx)
    by_cases hji : j = i
    · exact ⟨x, hji ▸ hj, hxz⟩
    by_cases hjm : j = M.mate i
    · rw [← M.gVr i]
      exact ⟨x, hjm ▸ hj, hxz⟩
    · exact (hzO.2 ⟨x, mem_iUnion.mpr ⟨⟨j, hji, hjm⟩, hj⟩, hxz⟩).elim
  · intro z hz
    exact ⟨hAO hz, image_mono (M.aDw i) hz⟩
theorem anM.mUC
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (M : anM e f R) (hf : e5 e f D2)
    (i : M.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ (O : Set X) (B : f '' M.pieces i → Qa X V3),
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧ O ⊆ W ∧
      O ∩ (f '' aac f D2) = f '' M.pieces i ∧
      ∀ z : f '' M.pieces i,
        (z : X) ∈ (B z).source ∧ (B z).source ⊆ O ∧
        (∀ k, (e k).symm.trans (B z) ∈ jz V3) ∧
        (∀ y ∈ (B z).source,
          y ∈ f '' M.pieces i ↔ y ∈ R ∧ B z y 0 = 0 ∧ B z y 1 = 0) ∧
        ∃ (x y : V2) (C : aU6 e f R x y),
          f x = z ∧ (B z : X → V3) = C.chart ∧ (B z).source ⊆ C.chart.source := by
  classical
  obtain ⟨O, hO, hAO, hOW, c9w⟩ := M.mVl hf i hW hAW
  have abp (z : f '' M.pieces i) : ∃ B : Qa X V3,
      (z : X) ∈ B.source ∧ B.source ⊆ O ∧
      (∀ k, (e k).symm.trans B ∈ jz V3) ∧
      (∀ y ∈ B.source,
        y ∈ f '' M.pieces i ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0) ∧
      ∃ (x y : V2) (C : aU6 e f R x y),
        f x = z ∧ (B : X → V3) = C.chart ∧ B.source ⊆ C.chart.source := by
    obtain ⟨x, hx, hxz⟩ := z.property
    let a : aac f D2 := ⟨x, M.aDw i hx⟩
    obtain ⟨C⟩ := M.crossings x a.property.1 (M.ae4 a) (M.ae4 a).property.1
      (M.dg7 a).symm (M.cMq a).symm
    let B := C.chart.restrOpen O hO
    refine ⟨B, ⟨hxz ▸ C.point, hAO z.property⟩, fun _ hy ↦ hy.2, ?_, ?_,
      x, M.ae4 a, C, hxz, rfl, fun _ hy ↦ hy.1⟩
    · intro k
      apply (amL _).mpr
      exact ((amL _).mp (C.compatible k)).mono
        ((e k).symm.trans B).open_source (fun _ hy ↦ ⟨hy.1, hy.2.1⟩)
    · intro y hy
      rw [← c9w, mem_inter_iff, and_iff_right hy.2]
      exact C.mVk y hy.1
  choose B hB using abp
  exact ⟨O, B, hO, hAO, hOW, c9w, hB⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem anM.kkw
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {f : V2 → X} {R : Set X}
    (M : anM e f R) (hf : e5 e f D2)
    (i : M.Index) (hi : M.mate i ≠ i) :
    ∃ (P Q : SimplicialComplex ℝ V2) (U V : Set D2) (O : Set X)
        (B : f '' M.pieces i → Qa X V3),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ D2 ∧ Q.space ⊆ D2 ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces i ⊆ U ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces (M.mate i) ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      M.pieces i ⊆ P.space ∧ M.pieces (M.mate i) ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      e5 e f P.space ∧ e5 e f Q.space ∧
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧
      (∀ x ∈ D2, f x ∈ O → x ∈ P.space ∪ Q.space) ∧
      O ∩ (f '' P.space ∩ f '' Q.space) = f '' M.pieces i ∧
      ∀ y : f '' M.pieces i,
        (y : X) ∈ (B y).source ∧ (B y).source ⊆ O ∧
        (∀ k, (e k).symm.trans (B y) ∈ jz V3) ∧
        (∀ z ∈ (B y).source, z ∈ f '' P.space ↔ B y z 0 = 0 ∧ z ∈ R) ∧
        (∀ z ∈ (B y).source, z ∈ f '' Q.space ↔ B y z 1 = 0 ∧ z ∈ R) ∧
        (∀ z ∈ (B y).source,
          z ∈ f '' M.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
        ((B y).source ⊆ interior R ∨
          ((∀ z ∈ (B y).source, z ∈ R ↔ 0 ≤ B y z 2) ∧
            ∀ z ∈ (B y).source, z ∈ frontier R ↔ B y z 2 = 0)) := by
  classical
  obtain ⟨P, Q, U, V, O, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
      hO, hTO, kL, hinter⟩ := M.mZB hf i hi
  have mZG : InjOn f P.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hPi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have mZH : InjOn f Q.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hQi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have abp (y : f '' M.pieces i) : ∃ T : Qa X V3,
      (y : X) ∈ T.source ∧ T.source ⊆ O ∧
      (∀ k, (e k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ f '' P.space ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' Q.space ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' M.pieces i ↔ z ∈ R ∧ T z 0 = 0 ∧ T z 1 = 0) ∧
      (T.source ⊆ interior R ∨
        ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
          ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) := by
    obtain ⟨x, hx, hxy⟩ := y.property
    let a : aac f D2 := ⟨x, M.aDw i hx⟩
    have haQ : (M.ae4 a : V2) ∈ Q.space := hmQ (M.bU3 i a hx)
    have hne : x ≠ (M.ae4 a : V2) := (M.dg7 a).symm
    have hval : f x = f (M.ae4 a) := (M.cMq a).symm
    obtain ⟨C⟩ := M.crossings x a.property.1 (M.ae4 a) (M.ae4 a).property.1 hne hval
    obtain ⟨T, hxT, mZI, lV, hleft, hright, mJ, wD, _⟩ :=
      C.mZJ hf (P.adC hP)
        (Q.adC hQ) hPD hQD mZG mZH (hiP hx) haQ hval
        hO (hTO ⟨x, hx, rfl⟩) kL hinter
    exact ⟨T, hxy ▸ hxT, mZI, lV, hleft, hright, mJ, wD⟩
  choose B hB using abp
  exact ⟨P, Q, U, V, O, B, hP, hQ, hPD, hQD, hPQ, hU, hV,
    hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, bpB, akn,
    hO, hTO, kL, hinter, hB⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Qrim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abgL
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R)
    (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {j : V2 → t.Carrier} (hj : e5 t.charts j D)
    (hji : IsEmbedding (fun x : D => j x))
    (hjR : MapsTo j D (t.projection ⁻¹' R))
    (kZ : ∀ x : D, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V2) ∈ Qrim)
    (rim : C(Qrim, wS))
    (lW : ∀ x : Qrim, t.projection (j x) = (rim x : M))
    {base : wS} (q : Path base (rim ajf))
    (aEH : Subgroup (FundamentalGroup wS base))
    (hout : q.auX (acZ.map rim.continuous) ∉ aEH) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V2),
      IsOpen W ∧ wS = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Qrim ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      ∃ (n : ℕ) (order : Fin n → K.faces),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        ∃ P : ℕ → SimplicialComplex ℝ V2,
          (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
            (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
          (P 0).space = ∅ ∧ (P n).space = K.space ∧ Monotone P ∧
          ∃ (boundary : Fin n → Bool)
            (Q : Fin n → Qa t.Carrier V3)
            (B : Fin n → Qa s.Carrier V3)
            (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier),
            (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
            (∀ i : Fin n,
              (P (i.val + 1)).space = (P i.val).space ∪
                convexHull ℝ ((order i).val : Set V2)) ∧
            (∀ i : Fin n,
              (boundary i = true → (P (i.val + 1)).space ⊆ Qrim) ∧
              (boundary i = false → Qrim ⊆ (P i.val).space)) ∧
            (∀ i, InjOn (step.projection ∘ step.inclusion) (Q i).source ∧
              (∀ k, (t.charts k).symm.trans (Q i) ∈ jz V3) ∧
              (∀ k, (s.charts k).symm.trans (B i) ∈ jz V3) ∧
              (Q i).target = (B i).target ∧
              (∀ y, Q i y = B i (step.projection (step.inclusion y))) ∧
              MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source ∧
              EqOn ((step.projection ∘ step.inclusion) ∘ (Q i).symm)
                (B i).symm (B i).target ∧
              (J i).faces.Finite ∧ Convex ℝ (J i).space ∧ (J i).space ⊆ (Q i).target ∧
              (boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W) ∧
              ((B i).source ⊆ interior (s.projection ⁻¹' R) ∨
                ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
                  (∀ y ∈ (B i).source,
                    y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
                  ∀ y ∈ (B i).source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)) ∧
            (∀ a, IsOpen (U a)) ∧
            (∀ i, U (order i) ⊆ (Q i).source ∩ (Q i) ⁻¹' interior (J i).space) ∧
            ∃ states : ℕ → e2h t K U R wS,
              (states 0).map = j ∧
              (∀ i (hi : i < n),
                ∃ motion : bBs step K (P i) (P (i + 1)) (states i).map
                  (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R wS (boundary ⟨i, hi⟩),
                  (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
              (∀ i k, i ≤ k → k ≤ n →
                EqOn (states k).map (states i).map (P i).space) ∧
              (∀ a : K.faces,
                InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
                  (convexHull ℝ (a.val : Set V2))) ∧
              ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (aWJ : C(Qrim, wS))
                (eta : rim.Homotopy aWJ),
                Qf (fun z : I × t.Carrier => G z.1 z.2) ∧
                Qf (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
                (∀ x, G 0 x = x) ∧
                (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
                  (G a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
                (states n).map = G 1 ∘ j ∧
                (∀ a x, (eta (a, x) : M) = t.projection (G a (j x))) ∧
                (∀ x : Qrim, t.projection ((states n).map x) = (aWJ x : M)) ∧
                (q.trans (eta.evalAt ajf)).auX
                  (acZ.map aWJ.continuous) ∉ aEH := by
  have hjF (x : Qrim) : t.projection (j x) ∈ wS := by
    rw [lW x]
    exact (rim x).property
  obtain ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, kL,
    n, order, horder, aeP, zW, P, hP, a35, hPn, hmon,
    boundary, Q, B, J, U, fq, dZi, f91, abp, hU, eDA,
    states, fv6, bPs, aBd, n8⟩ :=
    step.abgJ he hF hopen hj hji hjR kZ hjF
  have fv7 (x : Qrim) : t.projection ((states 0).map x) = (rim x : M) := by
    rw [fv6, lW x]
  obtain ⟨G, aWJ, eta, hG, hGi, hzero, aKF, hfinal, htrace, b3k, bOA⟩ :=
    step.abgM hKs states bPs rim fv7 q aEH hout
  refine ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, kL,
    n, order, horder, aeP, zW, P, hP, a35, hPn, hmon,
    boundary, Q, B, J, U, fq, dZi, f91, abp, hU, eDA,
    states, fv6, bPs, aBd, n8,
    G, aWJ, eta, hG, hGi, hzero, aKF, ?_, ?_, b3k, bOA⟩
  · rw [fv6] at hfinal
    exact hfinal
  · intro a x
    rw [htrace a x, fv6]
end Geometry.aaU
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem adW.kcC
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {D S R U : Set X}
    (b : adW e D S) (hR : Qe R) (he : j3 e R)
    (hDR : D ⊆ interior R) (hU : IsOpen U) (hDU : D ⊆ U) :
    ∃ Q : Qa X V3,
      D ⊆ Q.source ∧ Q.source ⊆ U ∩ interior R ∧ Q.target = ball (0 : V3) 1 ∧
      ∀ i, (e i).symm.trans Q ∈ jz V3 := by
  obtain ⟨sph⟩ := b.dYb
  let V := U ∩ interior R
  have hV : IsOpen V := hU.inter isOpen_interior
  have hDV : D ⊆ V := subset_inter hDU hDR
  obtain ⟨t,L,HB,c,hL,hc,hi,_,hbase,_,δ,hδ,aqE,hcV,hopen⟩ :=
    sph.qNj hR he (b.aoY.trans hDR)
      hV (b.aoY.trans hDV)
  have hsub : L.space ×ˢ Icc (-δ) δ ⊆ L.space ×ˢ Icc (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  obtain ⟨K,hK,hKs⟩ := L.bJ0 hL (by linarith : -δ < δ)
  have bAO : e5 e c (L.space ×ˢ Icc (-δ) δ) :=
    hKs ▸ hc.restrict_finite K hK (hKs.subset.trans hsub)
  have e1C : Topology.IsEmbedding
      (fun z : (L.space ×ˢ Icc (-δ) δ : Set ((t → ℝ × V3) × ℝ)) => c z) :=
    hi.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ (fun z => hsub z.property))
  obtain ⟨a,_,_,D',⟨b'⟩,eCn,eCo⟩ := b.iPh sph
    he.cover he.compatible L hL HB c hδ bAO e1C hbase (hopen δ hδ le_rfl)
  obtain ⟨Q,hQS,hQT,_,_,hQ⟩ := b'.qRA he.compatible
  refine ⟨Q,hQS.symm ▸ eCn,?_,hQT,hQ⟩
  rw [hQS]
  exact interior_subset.trans (eCo.trans
    (union_subset hDV (image_subset_iff.mpr (fun _ hz => (hcV hz).1))))
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
theorem aaqu
    {X ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    {e : ι → Qa X V3} (S : κ → Set X)
    (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ O : κ → Set X, (∀ i, IsOpen (O i) ∧ S i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (O i) (O j)) := by
  have hd : Pairwise (fun i j => Disjoint (𝓝ˢ (S i)) (𝓝ˢ (S j))) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact (sS i).isCompact
      (sS j).isCompact (hdis hij)).disjoint_nhdsSet
  exact hd.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (S i))
theorem qLE
    {X ι κ : Type*} [MetricSpace X] [Finite κ]
    {e : ι → Qa X V3} {R U : Set X}
    (S : κ → Set X) (sS : ∀ i, oG e (S i))
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hR : Qe R) (he : j3 e R)
    (hSR : ∀ i, S i ⊆ interior R) (hU : IsOpen U) (hSU : ∀ i, S i ⊆ U) :
    ∃ (t : κ → Finset R) (F : ∀ i, X → (t i → ℝ × V3))
      (N : ∀ i, SimplicialComplex ℝ (t i → ℝ × V3))
      (HB : ∀ i, (N i).space ≃ₜ S i)
      (c : ∀ i, (t i → ℝ × V3) × ℝ → X) (δ : κ → ℝ),
      (∀ i, Qf (F i) ∧
        (∀ j, k7 (F i ∘ (e j).symm) (e j).target) ∧
        InjOn (F i) R ∧ (N i).space = F i '' S i) ∧
      (∀ i, (N i).faces.Finite ∧
        e5 e (c i) ((N i).space ×ˢ J) ∧
        Topology.IsEmbedding (fun z : ((N i).space ×ˢ J :
          Set ((t i → ℝ × V3) × ℝ)) => c i z) ∧
        MapsTo (c i) ((N i).space ×ˢ J) R ∧
        (∀ x : (N i).space, c i ((x : t i → ℝ × V3), 0) = HB i x) ∧
        (∀ z : ((N i).space ×ˢ J : Set ((t i → ℝ × V3) × ℝ)),
          c i z ∈ S i ↔ (z : (t i → ℝ × V3) × ℝ).2 = 0) ∧
        0 < δ i ∧ δ i ≤ 1 / 2 ∧
        MapsTo (c i) ((N i).space ×ˢ Icc (-δ i) (δ i)) (U ∩ interior R) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ δ i →
          IsOpen (c i '' ((N i).space ×ˢ Ioo (-ε) ε))) ∧
      Pairwise (fun i j =>
        Disjoint (c i '' ((N i).space ×ˢ Icc (-δ i) (δ i)))
          (c j '' ((N j).space ×ˢ Icc (-δ j) (δ j)))) := by
  classical
  obtain ⟨O, hO, hOd⟩ := aaqu S sS hdis
  have hall (i : κ) := (sS i).gQ3 hR he (hSR i)
    ((hO i).1.inter hU) (fun x hx => ⟨(hO i).2 hx, hSU i hx⟩)
  choose t F N HB c hFc hF hFi hNs hN hPL hc hcR hc0 hcz δ hδ aqC lU hopen using hall
  refine ⟨t, F, N, HB, c, δ, fun i => ⟨hFc i, hF i, hFi i, hNs i⟩, ?_, ?_⟩
  · intro i
    exact ⟨hN i, hPL i, hc i, hcR i, hc0 i, hcz i, hδ i, aqC i,
      fun _ hz => ⟨(lU i hz).1.2, (lU i hz).2⟩, hopen i⟩
  · intro i j hij
    apply (hOd hij).mono
    · rintro _ ⟨z, hz, rfl⟩
      exact (lU i hz).1.1
    · rintro _ ⟨z, hz, rfl⟩
      exact (lU j hz).1.1
end PoincareMT.aY
end
section
open Set Geometry Module
open scoped Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaql
    {E X : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qa X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (H : V3 →ᴬ[ℝ] ℝ) (U : Set V3),
      H.linear ≠ 0 ∧
      (∀ x, H x = 0 ↔ x ∈ affineSpan ℝ (A '' (s : Set E))) ∧
      IsOpen U ∧ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) ⊆ U ∧
      ∀ x ∈ U, H x = 0 ↔ x ∈ convexHull ℝ (A '' (s : Set E)) := by
  classical
  let T := convexHull ℝ (A '' (s : Set E))
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hgi (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      (Q.injOn (hmap hx) (hmap hy) ((hA hx).trans (hxy.trans (hA hy).symm)))
  have hdim : finrank ℝ (affineSpan ℝ (A '' (s : Set E))).direction = 2 := by
    have hi := A.toAffineMap.c4o
      (p := ((↑) : s → E)) (K.indep hs) (by rw [Subtype.range_coe]; exact hAi)
    have hrange : range (A.toAffineMap ∘ ((↑) : s → E)) = A '' (s : Set E) := by
      rw [range_comp, Subtype.range_coe]
      rfl
    have hh := hi.finrank_vectorSpan (n := 2) (by simpa using hs3)
    rw [hrange] at hh
    rw [direction_affineSpan]
    exact hh
  have hne : (A '' (s : Set E)).Nonempty :=
    (K.nonempty_of_mem_faces hs).to_set.image A
  obtain ⟨H₀, hH₀, adH⟩ :=
    (affineSpan ℝ (A '' (s : Set E))).f5Z
      (by simp) hdim (hne.mono (subset_affineSpan ℝ _))
  let H : V3 →ᴬ[ℝ] ℝ := ⟨H₀, H₀.continuous_of_finiteDimensional⟩
  let U := interior {x | x ∈ T ↔ x ∈ affineSpan ℝ T}
  refine ⟨H, U, hH₀, adH, isOpen_interior, ?_, ?_⟩
  · intro x hx
    exact mem_interior_iff_mem_nhds.mpr
      (fsL hx)
  · intro x hx
    have hxt := interior_subset hx
    change x ∈ T ↔ x ∈ affineSpan ℝ T at hxt
    rw [affineSpan_convexHull] at hxt
    exact (adH x).trans hxt.symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem oG.qLs
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qe R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : P2 → X) (hj : Qg j Disk)
    (kZ : ∀ z ∈ Disk, j z ∈ S ↔ z ∈ Rim) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (N : SimplicialComplex ℝ (t → ℝ × V3))
      (HB : N.space ≃ₜ S) (c : (t → ℝ × V3) × ℝ → X)
      (ε : ℝ) (positive : Bool),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ N.space = F '' S ∧
      N.faces.Finite ∧ e5 e c (N.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)) => c z) ∧
      (∀ x : N.space, c ((x : t → ℝ × V3), 0) = HB x) ∧
      (∀ z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)), c z ∈ S ↔ z.1.2 = 0) ∧
      0 < ε ∧ ε ≤ 1 / 4 ∧
      MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
      (∀ η : ℝ, 0 < η → η ≤ ε → IsOpen (c '' (N.space ×ˢ Ioo (-η) η))) ∧
      (c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε))) ∩
        (j '' Disk) = j '' Rim := by
  classical
  obtain ⟨t,F,N,HB,c,hFc,hF,hFi,hNF,hN,hc,hci,_,hc0,hcz,r,hr,a9N,cQ,hopen⟩ :=
    s.gQ3 hR he hSR hU hSU
  let E := t → ℝ × V3
  let A := N.space
  let : CompactSpace A := isCompact_iff_compactSpace.mp (N.adC hN)
  let f : A × I → X := fun z => c ((z.1 : E),r * (z.2 : ℝ))
  have hbound (z : A × I) : ((z.1 : E),r * (z.2 : ℝ)) ∈ N.space ×ˢ I := by
    refine ⟨z.1.property,?_,?_⟩ <;> nlinarith [z.2.property.1,z.2.property.2]
  have hfc : Qf f := hc.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))) hbound
  have hfi : Function.Injective f := by
    intro z w hzw
    have heq := congrArg Subtype.val (hci.injective
      (a₁ := ⟨_,hbound z⟩) (a₂ := ⟨_,hbound w⟩) hzw)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst heq)
    · exact Subtype.ext (mul_left_cancel₀ hr.ne' (congrArg Prod.snd heq))
  let C := hfc.isClosedEmbedding hfi |>.isEmbedding.toHomeomorph
  let O := c '' (N.space ×ˢ Ioo (-r) r)
  have hOK : O ⊆ range f := by
    rintro _ ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
    have huI : u / r ∈ I := by
      constructor
      · apply (le_div_iff₀ hr).mpr
        linarith [hu.1]
      · apply (div_le_iff₀ hr).mpr
        linarith [hu.2]
    refine ⟨(⟨x,hx⟩,⟨u / r,huI⟩),?_⟩
    change c (x,r * (u / r)) = c (x,u)
    rw [mul_div_cancel₀ _ hr.ne']
  have hSO : S ⊆ O := by
    intro x hx
    refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,by linarith,hr⟩,?_⟩
    rw [hc0]
    exact congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩)
  have hzero (z : A × I) : (C z : X) ∈ S ↔ (z.2 : ℝ) = 0 := by
    change c ((z.1 : E),r * (z.2 : ℝ)) ∈ S ↔ _
    rw [hcz ⟨_,hbound z⟩]
    exact mul_eq_zero.trans (or_iff_right hr.ne')
  obtain ⟨a,δ,positive,_,_,hδ,aqE,_,_,kO⟩ :=
    aaqr C (hopen r hr le_rfl) hOK hSO hzero j hj kZ
  let ε := r * δ
  have hε : 0 < ε := mul_pos hr hδ
  have hεr : ε ≤ r := by dsimp [ε]; nlinarith
  have au7 : ε ≤ 1 / 4 := by dsimp [ε]; nlinarith
  have bqC (z : E × ℝ) (hz : z.1 ∈ N.space)
      (ht : if positive then z.2 ∈ Ico (-ε) 0 else z.2 ∈ Ioc 0 ε) :
      c z ∉ j '' Disk := by
    have htime : |z.2| ≤ ε := by
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢ <;>
        exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have htI : z.2 / r ∈ I := by
      have hb := abs_le.mp htime
      constructor
      · apply (le_div_iff₀ hr).mpr
        linarith [hb.1]
      · apply (div_le_iff₀ hr).mpr
        linarith [hb.2]
    have hh := kO (⟨z.1,hz⟩,⟨z.2 / r,htI⟩) (by
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢
      · exact ⟨div_pos ht.1 hr,(div_le_iff₀ hr).mpr (by nlinarith [ht.2])⟩
      · exact ⟨(le_div_iff₀ hr).mpr (by nlinarith [ht.1]),div_neg_of_neg_of_pos ht.2 hr⟩)
    change c (z.1,r * (z.2 / r)) ∉ j '' Disk at hh
    rwa [mul_div_cancel₀ _ hr.ne'] at hh
  refine ⟨t,F,N,HB,c,ε,positive,hFc,hF,hFi,hNF,hN,hc,hci,hc0,hcz,hε,au7,?_,?_,?_⟩
  · exact cQ.mono (prod_mono subset_rfl
      (Icc_subset_Icc (neg_le_neg hεr) hεr)) subset_rfl
  · intro η hη hηε
    exact hopen η hη (hηε.trans hεr)
  · apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hjx⟩
      have ht0 : z.2 = 0 := by
        by_contra ht0
        apply bqC z hz.1 _ hjx
        cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz ⊢
        · exact ⟨lt_of_le_of_ne hz.2.1 (Ne.symm ht0),hz.2.2⟩
        · exact ⟨hz.2.1,lt_of_le_of_ne hz.2.2 ht0⟩
      obtain ⟨w,hw,hew⟩ := hjx
      refine ⟨w,(kZ w hw).mp ?_,hew⟩
      have hzI : z ∈ N.space ×ˢ I := ⟨hz.1,by rw [ht0]; norm_num⟩
      exact hew ▸ (hcz ⟨z,hzI⟩).mpr ht0
    · rintro _ ⟨z,hz,rfl⟩
      have hzS := (kZ z (sphere_subset_closedBall hz)).mpr hz
      refine ⟨?_,⟨z,sphere_subset_closedBall hz,rfl⟩⟩
      refine ⟨((HB.symm ⟨j z,hzS⟩ : E),0),⟨(HB.symm ⟨j z,hzS⟩).property,?_⟩,?_⟩
      · cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
          exact ⟨by linarith,by linarith⟩
      · rw [hc0]
        exact congrArg Subtype.val (HB.apply_symm_apply ⟨j z,hzS⟩)
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "Disk" => closedBall (0 : P2) 1
local notation "Rim" => sphere (0 : P2) 1
theorem oG.aamY
    {X ι T : Type*} [MetricSpace X]
    [Qb T] [CompactSpace T] [PreconnectedSpace T]
    {e : ι → Qa X V3} {R S U : Set X}
    (s : oG e S) (hR : Qe R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hU : IsOpen U) (hSU : S ⊆ U)
    (j : P2 × T → X) (hj : Qf (fun z : Disk × T => j (z.1,z.2)))
    (kZ : ∀ z ∈ Disk, ∀ t : T, j (z,t) ∈ S ↔ z ∈ Rim) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (N : SimplicialComplex ℝ (t → ℝ × V3))
      (HB : N.space ≃ₜ S) (c : (t → ℝ × V3) × ℝ → X)
      (ε : ℝ) (positive : Bool),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ N.space = F '' S ∧
      N.faces.Finite ∧ e5 e c (N.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)) => c z) ∧
      (∀ x : N.space, c ((x : t → ℝ × V3), 0) = HB x) ∧
      (∀ z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)), c z ∈ S ↔ z.1.2 = 0) ∧
      0 < ε ∧ ε ≤ 1 / 4 ∧
      MapsTo c (N.space ×ˢ Icc (-ε) ε) (U ∩ interior R) ∧
      (∀ η : ℝ, 0 < η → η ≤ ε → IsOpen (c '' (N.space ×ˢ Ioo (-η) η))) ∧
      (c '' (N.space ×ˢ (if positive then Icc (-ε) 0 else Icc 0 ε))) ∩
        (j '' (Disk ×ˢ (univ : Set T))) = j '' (Rim ×ˢ (univ : Set T)) := by
  classical
  obtain ⟨t,F,N,HB,c,hFc,hF,hFi,hNF,hN,hc,hci,_,hc0,hcz,r,hr,a9N,cQ,hopen⟩ :=
    s.gQ3 hR he hSR hU hSU
  let E := t → ℝ × V3
  let A := N.space
  let : CompactSpace A := isCompact_iff_compactSpace.mp (N.adC hN)
  let f : A × I → X := fun z => c ((z.1 : E),r * (z.2 : ℝ))
  have hbound (z : A × I) : ((z.1 : E),r * (z.2 : ℝ)) ∈ N.space ×ˢ I := by
    refine ⟨z.1.property,?_,?_⟩ <;> nlinarith [z.2.property.1,z.2.property.2]
  have hfc : Qf f := hc.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))) hbound
  have hfi : Function.Injective f := by
    intro z w hzw
    have heq := congrArg Subtype.val (hci.injective
      (a₁ := ⟨_,hbound z⟩) (a₂ := ⟨_,hbound w⟩) hzw)
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst heq)
    · exact Subtype.ext (mul_left_cancel₀ hr.ne' (congrArg Prod.snd heq))
  let C := hfc.isClosedEmbedding hfi |>.isEmbedding.toHomeomorph
  let O := c '' (N.space ×ˢ Ioo (-r) r)
  have hOK : O ⊆ range f := by
    rintro _ ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
    have huI : u / r ∈ I := by
      constructor
      · apply (le_div_iff₀ hr).mpr
        linarith [hu.1]
      · apply (div_le_iff₀ hr).mpr
        linarith [hu.2]
    refine ⟨(⟨x,hx⟩,⟨u / r,huI⟩),?_⟩
    change c (x,r * (u / r)) = c (x,u)
    rw [mul_div_cancel₀ _ hr.ne']
  have hSO : S ⊆ O := by
    intro x hx
    refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,by linarith,hr⟩,?_⟩
    rw [hc0]
    exact congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩)
  have hzero (z : A × I) : (C z : X) ∈ S ↔ (z.2 : ℝ) = 0 := by
    change c ((z.1 : E),r * (z.2 : ℝ)) ∈ S ↔ _
    rw [hcz ⟨_,hbound z⟩]
    exact mul_eq_zero.trans (or_iff_right hr.ne')
  obtain ⟨a,δ,positive,_,_,hδ,aqE,_,_,kO⟩ :=
    aapZ C (hopen r hr le_rfl) hOK hSO hzero j hj kZ
  let ε := r * δ
  have hε : 0 < ε := mul_pos hr hδ
  have hεr : ε ≤ r := by dsimp [ε]; nlinarith
  have au7 : ε ≤ 1 / 4 := by dsimp [ε]; nlinarith
  have bqC (z : E × ℝ) (hz : z.1 ∈ N.space)
      (ht : if positive then z.2 ∈ Ico (-ε) 0 else z.2 ∈ Ioc 0 ε) :
      c z ∉ j '' (Disk ×ˢ (univ : Set T)) := by
    have htime : |z.2| ≤ ε := by
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢ <;>
        exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have htI : z.2 / r ∈ I := by
      have hb := abs_le.mp htime
      constructor
      · apply (le_div_iff₀ hr).mpr
        linarith [hb.1]
      · apply (div_le_iff₀ hr).mpr
        linarith [hb.2]
    have hh := kO (⟨z.1,hz⟩,⟨z.2 / r,htI⟩) (by
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at ht ⊢
      · exact ⟨div_pos ht.1 hr,(div_le_iff₀ hr).mpr (by nlinarith [ht.2])⟩
      · exact ⟨(le_div_iff₀ hr).mpr (by nlinarith [ht.1]),div_neg_of_neg_of_pos ht.2 hr⟩)
    change c (z.1,r * (z.2 / r)) ∉ j '' (Disk ×ˢ (univ : Set T)) at hh
    rwa [mul_div_cancel₀ _ hr.ne'] at hh
  refine ⟨t,F,N,HB,c,ε,positive,hFc,hF,hFi,hNF,hN,hc,hci,hc0,hcz,hε,au7,?_,?_,?_⟩
  · exact cQ.mono (prod_mono subset_rfl
      (Icc_subset_Icc (neg_le_neg hεr) hεr)) subset_rfl
  · intro η hη hηε
    exact hopen η hη (hηε.trans hεr)
  · apply Subset.antisymm
    · rintro x ⟨⟨z,hz,rfl⟩,hjx⟩
      have ht0 : z.2 = 0 := by
        by_contra ht0
        apply bqC z hz.1 _ hjx
        cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz ⊢
        · exact ⟨lt_of_le_of_ne hz.2.1 (Ne.symm ht0),hz.2.2⟩
        · exact ⟨hz.2.1,lt_of_le_of_ne hz.2.2 ht0⟩
      obtain ⟨⟨w,t⟩,⟨hw,ht⟩,hew⟩ := hjx
      refine ⟨(w,t),⟨(kZ w hw t).mp ?_,ht⟩,hew⟩
      have hzI : z ∈ N.space ×ˢ I := ⟨hz.1,by rw [ht0]; norm_num⟩
      exact hew ▸ (hcz ⟨z,hzI⟩).mpr ht0
    · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
      have hzS := (kZ z (sphere_subset_closedBall hz) t).mpr hz
      refine ⟨?_,⟨(z,t),⟨sphere_subset_closedBall hz,ht⟩,rfl⟩⟩
      refine ⟨((HB.symm ⟨j (z,t),hzS⟩ : E),0),⟨(HB.symm ⟨j (z,t),hzS⟩).property,?_⟩,?_⟩
      · cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
          exact ⟨by linarith,by linarith⟩
      · rw [hc0]
        exact congrArg Subtype.val (HB.apply_symm_apply ⟨j (z,t),hzS⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aaZz
    {E F : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = 3) (ci4 : Module.finrank ℝ F = 3)
    {P : Set E} {D : Set F} (hP : Qe P) (l7 : closure (interior P) = P)
    (e : frontier P ≃ₜ frontier D) (he : e.f8)
    (hD : Qe D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty) :
    c8 P3 P (frontier P) := by
  obtain ⟨K, hK, dXD, hPK⟩ := hP.bYC
  have edD : (frontier P).Nonempty :=
    (e.eBv hD hcv hne (by omega)).nonempty
  have bIh : P.Nonempty := edD.mono hP.isClosed.frontier_subset
  have hKne : (interior K.space).Nonempty := bIh.mono hPK
  obtain ⟨U, hU, hUc, hUf, _, hball, ayC⟩ := he.egB
    hD hcv hne ci4 hdim (K.adC hK) dXD hKne
    (hP.isClosed.frontier_subset.trans hPK) K hK rfl
  have hPU : P ⊆ closure U := qZ2 hUf ayC
    hP.isClosed Subset.rfl hPK
  have hUi : interior (closure U) = U := by
    rw [hball.aYn (by simp [Module.finrank_prod, hdim]),
      ← hUf, closure_sdiff_frontier, hU.interior_eq]
  have hPi : interior P ⊆ U := by
    rw [← hUi]
    exact interior_mono hPU
  have aaZA : (interior P).Nonempty := by
    rw [← closure_nonempty_iff, l7]
    exact bIh
  obtain ⟨x, hx⟩ := aaZA
  have hdis : Disjoint (frontier (interior P)) U := by
    apply disjoint_left.mpr
    intro y hy hyU
    have hyf : y ∈ frontier U := hUf.symm.subset (frontier_interior_subset hy)
    exact hyf.2 (hU.interior_eq.symm ▸ hyU)
  have hUP := hUc.isPreconnected.aTT isOpen_interior
    hdis ⟨x, hPi hx, hx⟩
  have hEq : P = closure U := Subset.antisymm hPU (by
    rw [← l7]
    exact closure_mono hUP)
  rwa [← hEq] at hball
theorem aaZB
    {E F ι : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = 3) (ci4 : Module.finrank ℝ F = 3)
    {P : Set E} {D : Set F} {a : ι → Qa E V3}
    (hP : Qe P) (ha : j3 a P)
    (e : frontier P ≃ₜ frontier D) (he : e.f8)
    (hD : Qe D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty) :
    c8 P3 P (frontier P) :=
  aaZz hdim ci4
    hP ha.aJn e he hD hcv hne
theorem aaYZ
    {E ι : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {P d k q : Set E} {a : ι → Qa E V3}
    (hP : Qe P) (ha : j3 a P)
    (hd : c8 (ℝ × ℝ) d q) (hk : c8 (ℝ × ℝ) k q)
    (hdk : d ∩ k = q) (cW : frontier P = d ∪ k) :
    c8 P3 P (d ∪ k) := by
  obtain ⟨e, he, _, _⟩ := hd.ehc hk hdk
  let f := (Homeomorph.setCongr cW).trans e
  have hf : f.f8 := he.setCongr cW.symm rfl
  have kF : Convex ℝ (aoI.aqr 1) := by
    rw [aoI.cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage
      (aoI.ci2 1 i)
  have h := aaZB hdim
    (by simp [Module.finrank_prod]) hP ha f hf
    (aoI.cMf (Or.inl rfl)) kF
    (aoI.c43 (Or.inl rfl))
  rwa [cW] at h
end PoincareMT.aY
end
section
open Set Metric Geometry Geometry.aSp
namespace Set
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem c8.iQm
    {a r : Set V4} (ha : c8 V3 a r) (haS : a ⊆ sphere)
    (hopen : IsOpen ((Subtype.val : sphere → V4) ⁻¹' (a \ r))) :
    c8 V3 (sphere \ (a \ r)) r := by
  classical
  let A : Set sphere := (Subtype.val : sphere → V4) ⁻¹' (a \ r)
  let R : Set sphere := (Subtype.val : sphere → V4) ⁻¹' r
  let K : Set V4 := sphere \ (a \ r)
  have hSc : Qe sphere := (isCompact_closedBall (0 : V4) 1).of_isClosed_subset
    isClosed_frontier isClosed_closedBall.frontier_subset
  let : CompactSpace sphere := isCompact_iff_compactSpace.mp hSc
  obtain ⟨p, hpa, hpr⟩ := ha.bnp.nonempty
  let pole : sphere := ⟨p, haS hpa⟩
  have hAc : IsConnected A := by
    refine ⟨⟨pole, hpa, hpr⟩, ?_⟩
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (by simpa using sdiff_subset.trans haS)]
    exact ha.bnp.isPreconnected
  have hRA : R ⊆ Aᶜ := fun _ hr hA => hA.2 hr
  have hAf : frontier A ⊆ R := by
    intro x hx
    have hcl : closure A ⊆ (Subtype.val : sphere → V4) ⁻¹' a :=
      closure_minimal (preimage_mono sdiff_subset)
        (ha.isCompact.isClosed.preimage continuous_subtype_val)
    have hxa := hcl hx.1
    by_contra hxr
    exact hx.2 (hopen.interior_eq.symm ▸ (show x ∈ A from ⟨hxa, hxr⟩))
  have bn3 : (Subtype.val : sphere → V4) '' Aᶜ = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hKc : Qe K := bn3 ▸ hopen.isClosed_compl.isCompact.image
    continuous_subtype_val
  have hrK : r ⊆ K := fun x hx => ⟨haS (ha.1 hx), fun h => h.2 hx⟩
  obtain ⟨J₀, _, hJ₀, dgJ, _, _⟩ := dXA.aN8
  obtain ⟨J₁, _, hJ₁, iQl, _, _⟩ := gQR.aN8
  obtain ⟨J, hJ, hJs⟩ := J₀.a8k J₁ hJ₀ hJ₁
  rw [dgJ, iQl, e0c] at hJs
  obtain ⟨D, b, hD, hDS, hKD, hpD, bLP⟩ :=
    J.egh hJ
      (isCompact_closedBall (0 : V4) 1) (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hJs
      (F := V3) (by simp) pole hKc sdiff_subset (by
        intro hpK
        exact hpK.2 ⟨hpa, hpr⟩)
  obtain ⟨Q, f, g, hQs, hQt, hf, hg, hQf, hQg, hgm, hgf, hfg⟩ :=
    hD.iPl (ContinuousLinearEquiv.refl ℝ V3) hDS bLP
  have bn8 : Aᶜ ⊆ Q.source := by
    intro x hx
    rw [hQs]
    exact hKD ⟨x.property, hx⟩
  have bAm : R ⊆ Q.source := hRA.trans bn8
  have hpQ : pole ∉ Q.source := by
    rw [hQs]
    exact fun h => hpD h.1
  have eAu : Q '' R = f '' r := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hQf x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, haS (ha.1 hx)⟩, hx, hQf _⟩
  have hrD : r ⊆ D := hrK.trans (hKD.trans sdiff_subset)
  have hfrC : f '' r ⊆ interior (closedBall (0 : V3) 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hQf ⟨x, haS (ha.1 hx)⟩, ← hQt]
    exact Q.map_source (bAm hx)
  obtain ⟨ea, hea, qZ4⟩ := ha.aXz (ContinuousLinearEquiv.refl ℝ V3)
  obtain ⟨_, Jr, _, _, hJr, mOb⟩ := ha.aN8
  let er := ea.aqz ha.1 isClosed_closedBall.frontier_subset qZ4
  have her : er.f8 := hea.aqz ha.1
    isClosed_closedBall.frontier_subset qZ4 Jr hJr mOb
  have hfr : fF f r := by
    rw [← mOb]
    exact hf.restrict Jr hJr (mOb.subset.trans hrD)
  obtain ⟨j, hj, _⟩ := hfr.akI (hgf.injOn.mono hrD)
  have c4V := hg
  obtain ⟨JC, hJC, mNN, _⟩ := c4V
  have aMn := (hj.symm.trans her).egB
    (isCompact_closedBall (0 : V3) 1) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp) (by simp)
    (isCompact_closedBall (0 : V3) 1) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hfrC JC hJC mNN
  obtain ⟨U, hU, _, hUf, hUC, hUB, hUE⟩ := aMn
  have hEq : Q '' Aᶜ = closure U :=
    Q.aaZt hAc hAf hRA
      hopen.isClosed_compl.isCompact bn8 hQt pole ⟨hpa, hpr⟩ hpQ hU
      (eAu.symm ▸ hUf) (hQt.symm ▸ hUC) hUB.isCompact (eAu.symm ▸ hUE)
  have wL : g '' closure U = K := by
    rw [← hEq, image_image, ← bn3]
    apply image_congr
    intro x hx
    rw [hQf]
    exact hgf ((hKD ⟨x.property, hx⟩).1)
  have aaZD : g '' (f '' r) = r := by
    rw [image_image]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change g (f x) ∈ r
      rwa [hgf (hrD hx)]
    · intro x hx
      exact ⟨x, hx, hgf (hrD hx)⟩
  have akj := hUB.aqT hg (hUC.trans interior_subset) hfg.injOn
  rw [wL, aaZD] at akj
  let coord : P3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨e, he, heb⟩ := akj.aXz coord
  exact ⟨akj.1, closedBall (0 : V3) 1, isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩, e, he, heb⟩
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
noncomputable def cLQ : C3 ≃ᴬ[ℝ] V3 :=
  let L : C3 ≃ₗ[ℝ] V3 :=
    { toFun := fun z => ![z.1.1, z.2, z.1.2]
      invFun := fun x => ((x 0, x 2), x 1)
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro r x; funext i; fin_cases i <;> rfl }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv
@[simp] theorem mHD (z : C3) :
    cLQ z = ![z.1.1, z.2, z.1.2] := rfl
@[simp] theorem afyc (x : V3) :
    cLQ.symm x = ((x 0, x 2), x 1) := rfl
private theorem aay1
    {X : Type*} [Qb X]
    (I B Q : Qa X V3)
    (hB : I.symm.trans B ∈ jz V3)
    (hQ : I.symm.trans Q ∈ jz V3)
    {y : X} (hyI : y ∈ I.source) (hyB : y ∈ B.source) (hyQ : y ∈ Q.source)
    (T : C3 ≃ᴬ[ℝ] V3) (hT : T 0 = B y)
    {V : Set V3} (hV : IsOpen V) (hyV : B y ∈ V)
    {O : Set V3} (hO : IsOpen O) (hyO : Q y ∈ O) :
    ∃ H : Qa V3 V3,
      H ∈ jz V3 ∧ Q y ∈ H.source ∧ H.source ⊆ O ∩ Q.target ∧
      H (Q y) = 0 ∧
      ∀ x ∈ H.source, Q.symm x ∈ B.source ∧ B (Q.symm x) ∈ V ∧
        H x = ![(T.symm (B (Q.symm x))).1.1,
          (T.symm (B (Q.symm x))).2, (T.symm (B (Q.symm x))).1.2] := by
  let C := (I.symm.trans Q).symm.trans (I.symm.trans B)
  have hC : C ∈ jz V3 :=
    (jz V3).trans ((jz V3).symm hQ) hB
  have hyC : Q y ∈ C.source := by
    change (Q y ∈ Q.target ∧ Q.symm (Q y) ∈ I.source) ∧
      (I (Q.symm (Q y)) ∈ I.target ∧ I.symm (I (Q.symm (Q y))) ∈ B.source)
    simpa only [Q.left_inv hyQ, I.left_inv hyI] using
      And.intro (And.intro (Q.map_source hyQ) hyI) (And.intro (I.map_source hyI) hyB)
  have hCy : C (Q y) = B y := by
    change B (I.symm (I (Q.symm (Q y)))) = B y
    rw [Q.left_inv hyQ, I.left_inv hyI]
  have aMK (x : V3) (hx : x ∈ C.source) : C x = B (Q.symm x) := by
    change B (I.symm (I (Q.symm x))) = B (Q.symm x)
    rw [I.left_inv hx.1.2]
  have wL (x : V3) (hx : x ∈ C.source) : Q.symm x ∈ B.source := by
    have hh := hx.2.2
    change I.symm (I (Q.symm x)) ∈ B.source at hh
    rwa [I.left_inv hx.1.2] at hh
  let E := T.symm.trans cLQ
  have hE : E.toHomeomorph.toOpenPartialHomeomorph ∈ jz V3 := by
    exact ⟨adV E.toContinuousAffineMap isOpen_univ,
      adV E.symm.toContinuousAffineMap isOpen_univ⟩
  let D := C.trans E.toHomeomorph.toOpenPartialHomeomorph
  have hD : D ∈ jz V3 := (jz V3).trans hC hE
  let U := O ∩ (C.source ∩ C ⁻¹' V)
  have hU : IsOpen U := hO.inter (C.isOpen_inter_preimage hV)
  let H := D.restrOpen U hU
  have hH : H ∈ jz V3 :=
    ⟨hD.1.mono H.open_source inter_subset_left,
      hD.2.mono H.open_target inter_subset_left⟩
  have hyH : Q y ∈ H.source :=
    ⟨⟨hyC, mem_univ _⟩, hyO, hyC, by change C (Q y) ∈ V; rw [hCy]; exact hyV⟩
  refine ⟨H, hH, hyH, fun x hx => ⟨hx.2.1, hx.1.1.1.1⟩, ?_, ?_⟩
  · change cLQ (T.symm (C (Q y))) = 0
    rw [hCy, ← hT, T.symm_apply_apply]
    funext i
    fin_cases i <;> rfl
  · intro x hx
    have hxC : x ∈ C.source := hx.1.1
    refine ⟨wL x hxC, (aMK x hxC) ▸ hx.2.2.2, ?_⟩
    change cLQ (T.symm (C x)) = _
    rw [aMK x hxC]
    rfl
theorem apP.aase
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hgi : InjOn g K.space) {y : X} (hyV : y ∉ g '' K.vertices)
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (caS : ∃ i, y ∈ (e i).source)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hyQ : y ∈ Q.source) {O : Set V3} (hO : IsOpen O) (hyO : Q y ∈ O) :
    ∃ H : Qa V3 V3,
      H ∈ jz V3 ∧ Q y ∈ H.source ∧ H.source ⊆ O ∩ Q.target ∧
      H (Q y) = 0 ∧
      (∀ x ∈ H.source, Q.symm x ∈ S ↔ H x 1 = 0) ∧
      (∀ x ∈ H.source,
        Q.symm x ∈ g '' convexHull ℝ ({w, p, q} : Set E) ↔
          H x 0 = 0 ∧ 0 ≤ H x 2) ∧
      (∀ x ∈ H.source, Q.symm x ∈ g '' segment ℝ p q ↔
        H x 0 = 0 ∧ H x 2 = 0) ∧
      ∀ x ∈ H.source,
        Q.symm x ∈ g '' intrinsicFrontier ℝ (convexHull ℝ ({w, p, q} : Set E)) ↔
          H x 0 = 0 ∧ H x 2 = 0 := by
  obtain ⟨B, V, T, hB, hyB, hV, hyV, hVB, hT, hS, adp, u6, cW⟩ :=
    h.aay2 hgi hyV hpq hwp hwq ht hy
  obtain ⟨i, hyi⟩ := caS
  obtain ⟨H, hH, hyH, hHO, a92, ae5⟩ :=
    aay1 (e i) B Q (hB i) (hQ i)
      hyi hyB hyQ T hT hV hyV hO hyO
  have hsource (x : V3) (hx : x ∈ H.source) :
      Q.symm x ∈ B.source ∧ T (T.symm (B (Q.symm x))) ∈ V := by
    exact ⟨(ae5 x hx).1, by simpa only [T.apply_symm_apply] using (ae5 x hx).2.1⟩
  have ckM (x : V3) (hx : x ∈ H.source) :
      H x 0 = (T.symm (B (Q.symm x))).1.1 := by rw [(ae5 x hx).2.2]; rfl
  have eMI (x : V3) (hx : x ∈ H.source) :
      H x 1 = (T.symm (B (Q.symm x))).2 := by rw [(ae5 x hx).2.2]; rfl
  have mHE (x : V3) (hx : x ∈ H.source) :
      H x 2 = (T.symm (B (Q.symm x))).1.2 := by rw [(ae5 x hx).2.2]; rfl
  refine ⟨H, hH, hyH, hHO, a92, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hh := hS _ (hsource x hx).2
    simpa only [T.apply_symm_apply, B.left_inv (hsource x hx).1, eMI x hx] using hh
  · intro x hx
    have hh := adp _ (hsource x hx).2
    simpa only [T.apply_symm_apply, B.left_inv (hsource x hx).1,
      ckM x hx, mHE x hx] using hh
  · intro x hx
    have hh := u6 _ (hsource x hx).2
    simpa only [T.apply_symm_apply, B.left_inv (hsource x hx).1,
      ckM x hx, mHE x hx, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using hh
  · intro x hx
    have hh := cW _ (hsource x hx).2
    simpa only [T.apply_symm_apply, B.left_inv (hsource x hx).1,
      ckM x hx, mHE x hx, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using hh
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qc E] [Qd ℝ E]
  [FiniteDimensional ℝ E]
theorem qVc
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K) :
    (K.auK N).space = closure (K.space \ N.space) := by
  apply Subset.antisymm
  · rw [K.gSI N]
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    apply (convex_convexHull ℝ (t : Set E)).e0X.trans
      (closure_mono ?_) hxt
    intro y hy
    refine ⟨K.convexHull_subset_space ht.1 (intrinsicInterior_subset hy), ?_⟩
    intro hyN
    exact ht.2 (K.bNj N hNK ht.1 hy hyN)
  · apply closure_minimal ?_ ((K.auK N).adC
      (K.gSJ N hK)).isClosed
    intro x hx
    exact ((K.mLb N hNK).symm.subset hx.1).resolve_left hx.2
theorem qVd
    (K N : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hNK : N ≤ K) :
    (N ⊓ K.auK N).space =
      (Subtype.val : K.space → E) ''
        frontier ((Subtype.val : K.space → E) ⁻¹' N.space) := by
  have czr := (N.adC (hK.subset hNK)).isClosed
  rw [K.c4R N (K.auK N) hNK
    (K.egW N),
    K.qVc N hK hNK,
    frontier_eq_closure_inter_closure,
    (czr.preimage continuous_subtype_val).closure_eq,
    Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have hcomp : (Subtype.val : K.space → E) ''
      ((Subtype.val : K.space → E) ⁻¹' N.space)ᶜ = K.space \ N.space := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxK, hxN⟩
      exact ⟨⟨x, hxK⟩, hxN, rfl⟩
  rw [hcomp]
  ext x
  constructor
  · rintro ⟨hxN, an3⟩
    exact ⟨⟨x, zV hNK hxN⟩, ⟨hxN, an3⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy
end Geometry.SimplicialComplex
namespace PoincareMT.aY
open Metric
local notation "V3" => (Fin 3 → ℝ)
theorem aiV.aaM2
    {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {L : Submodule ℤ (κ → ℝ)} [Qi L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D) (hpos : 0 < Fintype.card ι) :
    (Subtype.val : frontier (p7 ι κ L) → lY ι κ L) ''
        frontier ((Subtype.val : frontier (p7 ι κ L) →
          lY ι κ L) ⁻¹' aCn ι κ L (3 / 2)) =
      awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2)) := by
  let S := sphere (0 : ι → ℝ) 1
  let Y := (κ → ℝ) ⧸ L.toAddSubgroup
  let R := p7 ι κ L
  have hR : frontier R = S ×ˢ (univ : Set Y) := by
    change frontier (p7 ι κ L) = _
    rw [p7, frontier_prod_univ_eq,
      frontier_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
  let H : (S × Y) ≃ₜ frontier R :=
    { toEquiv :=
        { toFun := fun x => ⟨(x.1, x.2), hR.symm.subset ⟨x.1.property, mem_univ _⟩⟩
          invFun := fun x => (⟨x.val.1, (hR.subset x.property).1⟩, x.val.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q : (S × (κ → ℝ)) → (S × Y) := fun z => (z.1, QuotientAddGroup.mk z.2)
  have hq : IsLocalHomeomorph q :=
    (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      DiscreteTopology.isDiscrete).isCoveringMap.id_prod.isLocalHomeomorph
  let C : Set (S × (κ → ℝ)) := univ ×ˢ closedBall 0 (3 / 2)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ι → ℝ) 1)
  have hC : Qe C := isCompact_univ.prod (isCompact_closedBall _ _)
  have hqi : InjOn q C := by
    intro x hx y hy hxy
    exact Prod.ext (congrArg (Prod.fst : S × Y → S) hxy)
      (b.dIf hpos hx.2 hy.2 (congrArg Prod.snd hxy))
  have cW := mEv hq hC hqi
  have dA3 : frontier C = (univ : Set S) ×ˢ sphere (0 : κ → ℝ) (3 / 2) := by
    change frontier ((univ : Set S) ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) = _
    rw [frontier_univ_prod_eq, frontier_closedBall _ (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hmark : H '' (q '' C) =
      (Subtype.val : frontier R → lY ι κ L) ⁻¹'
        aCn ι κ L (3 / 2) := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z.1, z.2), ⟨z.1.property, hz.2⟩, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      refine ⟨q (⟨z.1, hz.1⟩, z.2), ⟨(⟨z.1, hz.1⟩, z.2), ⟨mem_univ _, hz.2⟩, rfl⟩, ?_⟩
      exact Subtype.ext hzx
  change (Subtype.val : frontier R → lY ι κ L) ''
    frontier ((Subtype.val : frontier R → lY ι κ L) ⁻¹'
      aCn ι κ L (3 / 2)) = _
  rw [← hmark, ← H.image_frontier, cW, dA3]
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(z.1, z.2), ⟨z.1.property, hz.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨H (q (⟨z.1, hz.1⟩, z.2)), ?_, rfl⟩
    exact ⟨q (⟨z.1, hz.1⟩, z.2),
      ⟨(⟨z.1, hz.1⟩, z.2), ⟨mem_univ _, hz.2⟩, rfl⟩, rfl⟩
theorem aiV.aaM3
    {ι κ α E : Type*} [Fintype ι] [Fintype κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ (κ → ℝ)} [Qi L] [IsZLattice ℝ L]
    {e : α → Qa (lY ι κ L) V3}
    {D : Set (lY ι κ L)}
    (b : aiV ι κ L e D)
    (he : j3 e (p7 ι κ L)) (hpos : 0 < Fintype.card ι)
    (A J : SimplicialComplex ℝ E) (hA : A.faces.Finite) (hJA : J ≤ A)
    (F : lY ι κ L → E) (hF : Qf F)
    (hinj : InjOn F (p7 ι κ L))
    (hAs : A.space = F '' frontier (p7 ι κ L))
    (hJs : J.space = F '' aCn ι κ L (3 / 2)) :
    (J ⊓ A.auK J).space =
      F '' (awr ι κ L ''
        (sphere (0 : ι → ℝ) 1 ×ˢ sphere (0 : κ → ℝ) (3 / 2))) := by
  let R := p7 ι κ L
  let T := aCn ι κ L (3 / 2)
  have hmark : D ∩ frontier R = T := by
    rcases b.position with ⟨hzero, _⟩ | ⟨_, _, _, _, _, hmark⟩
    · omega
    · exact hmark
  have hTR : T ⊆ frontier R := hmark.symm.subset.trans inter_subset_right
  let f : frontier R → A.space := fun x => ⟨F x, hAs.symm.subset ⟨x, x.property, rfl⟩⟩
  have : CompactSpace (frontier R) := isCompact_iff_compactSpace.mp
    ((bDR ι κ L).of_isClosed_subset isClosed_frontier
      he.closed.frontier_subset)
  have hf : Qf f := (hF.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact hinj (he.closed.frontier_subset x.property)
      (he.closed.frontier_subset y.property) (congrArg Subtype.val hxy)
  have hfs : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := hAs.subset hz
    exact ⟨⟨x, hx⟩, rfl⟩
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorphOfSurjective hfs
  have himage : H '' ((Subtype.val : frontier R → lY ι κ L) ⁻¹' T) =
      (Subtype.val : A.space → E) ⁻¹' J.space := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hJs.symm.subset ⟨y, hy, rfl⟩
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hJs.subset hx
      exact ⟨⟨y, hTR hy⟩, hy, Subtype.ext hyx⟩
  rw [A.qVd J hA hJA,
    ← himage, ← H.image_frontier, image_image]
  change (F ∘ (Subtype.val : frontier R → lY ι κ L)) ''
    frontier ((Subtype.val : frontier R → lY ι κ L) ⁻¹' T) = _
  exact (image_image F (Subtype.val : frontier R → lY ι κ L)
    (frontier ((Subtype.val : frontier R → lY ι κ L) ⁻¹' T))).symm.trans
      (congrArg (Set.image F) (b.aaM2 hpos))
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aaER
    {X κ : Type*} [Qb X] [Fintype κ]
    (L : Submodule ℤ (κ → ℝ)) [Qi L]
    {S A : Set X} (hS : IsClosed S) (hA : IsClosed A)
    [SimplyConnectedSpace S] [Qh S]
    [SimplyConnectedSpace A] [Qh A]
    (hinter : IsConnected (S ∩ A))
    (q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup)) :
    ∃ F : C(↥(S ∪ A),κ → ℝ),
      ∀ x, QuotientAddGroup.mk (F x) = q x := by
  classical
  have hp := (L.toAddSubgroup.isAddQuotientCoveringMap_of_comm
    DiscreteTopology.isDiscrete).isCoveringMap
  obtain ⟨x0,qSs,qSt⟩ := hinter.nonempty
  obtain ⟨y0,hy0⟩ := QuotientAddGroup.mk_surjective (q x0)
  let qS : C(S,(κ → ℝ) ⧸ L.toAddSubgroup) := q.comp ⟨Subtype.val,continuous_subtype_val⟩
  let qA : C(A,(κ → ℝ) ⧸ L.toAddSubgroup) := q.comp ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨f,⟨hf0,hf⟩,_⟩ := hp.existsUnique_continuousMap_lifts qS ⟨x0,qSs⟩ y0 hy0
  obtain ⟨g,⟨hg0,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts qA ⟨x0,qSt⟩ y0 hy0
  let : PreconnectedSpace ↥(S ∩ A) := isPreconnected_iff_preconnectedSpace.mp hinter.isPreconnected
  have hagree (x : X) (hxS : x ∈ S) (hxA : x ∈ A) : f ⟨x,hxS⟩ = g ⟨x,hxA⟩ := by
    have hh : (fun z : ↥(S ∩ A) => f ⟨z,z.property.1⟩) =
        fun z : ↥(S ∩ A) => g ⟨z,z.property.2⟩ := by
      apply hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (a := ⟨x0,qSs,qSt⟩)
      · exact hf0.trans hg0.symm
      · funext z
        exact (congrFun hf ⟨z,z.property.1⟩).trans (congrFun hg ⟨z,z.property.2⟩).symm
    exact congrFun hh ⟨x,hxS,hxA⟩
  let F : ↥(S ∪ A) → κ → ℝ := fun x =>
    if hx : (x : X) ∈ S then f ⟨x,hx⟩ else g ⟨x,x.property.resolve_left hx⟩
  have hFS (x : ↥(S ∪ A)) (hx : (x : X) ∈ S) : F x = f ⟨x,hx⟩ := by
    simp only [F,dif_pos hx]
  have hFA (x : ↥(S ∪ A)) (hx : (x : X) ∈ A) : F x = g ⟨x,hx⟩ := by
    dsimp only [F]
    split_ifs with hs
    · exact hagree x hs hx
    · rfl
  have hcont : Qf F := by
    have hs : Qg F ((Subtype.val : ↥(S ∪ A) → X) ⁻¹' S) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Qf (fun z : ((Subtype.val : ↥(S ∪ A) → X) ⁻¹' S) =>
          f ⟨z.val,z.property⟩) := by fun_prop
      exact hc.congr (fun z => (hFS z.val z.property).symm)
    have ha : Qg F ((Subtype.val : ↥(S ∪ A) → X) ⁻¹' A) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Qf (fun z : ((Subtype.val : ↥(S ∪ A) → X) ⁻¹' A) =>
          g ⟨z.val,z.property⟩) := by fun_prop
      exact hc.congr (fun z => (hFA z.val z.property).symm)
    have hc := hs.union_of_isClosed ha (hS.preimage continuous_subtype_val)
      (hA.preimage continuous_subtype_val)
    have heq : ((Subtype.val : ↥(S ∪ A) → X) ⁻¹' S) ∪
        ((Subtype.val : ↥(S ∪ A) → X) ⁻¹' A) = univ := by
      ext x
      exact iff_true_intro x.property
    rw [heq] at hc
    exact continuousOn_univ.mp hc
  refine ⟨⟨F,hcont⟩,?_⟩
  intro x
  change QuotientAddGroup.mk (F x) = q x
  rcases x.property with hx | hx
  · rw [hFS x hx]
    exact congrFun hf ⟨x,hx⟩
  · rw [hFA x hx]
    exact congrFun hg ⟨x,hx⟩
theorem oG.aaES
    {X α κ : Type*} [MetricSpace X] [Fintype κ]
    {e : α → Qa X V3} {S : Set X}
    (s : oG e S)
    (L : Submodule ℤ (κ → ℝ)) [Qi L]
    {A qA W : Set P2} {f : P2 → X}
    (hA : c8 P2 A qA)
    (hf : Qg f A) (hfi : InjOn f A)
    (hWA : W ⊆ A) (hW : IsConnected W)
    (kS : f '' A ∩ S = f '' W)
    (q : C(X,(κ → ℝ) ⧸ L.toAddSubgroup)) :
    ∃ F : C(↥(S ∪ f '' A),κ → ℝ),
      ∀ x, QuotientAddGroup.mk (F x) = q x := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  let fA : A → f '' A := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have hc : Qf fA := hf.domRestrict.subtype_mk _
  have hi : Function.Injective fA := fun x y h =>
    Subtype.ext (hfi x.property y.property (congrArg Subtype.val h))
  have hs : Function.Surjective fA := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let H : A ≃ₜ (f '' A) :=
    (hc.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hs
  have hcompact := hA.isCompact.image_of_continuousOn hf
  obtain ⟨_,C,_,hcv,hne,G,_,_⟩ := hA
  let : ContractibleSpace C := hcv.contractibleSpace (hne.mono interior_subset)
  let : Qh C := hcv.locallyPathConnectedSpace
  let : ContractibleSpace A := G.contractibleSpace
  let : Qh A := G.isOpenEmbedding.locallyPathConnectedSpace
  let : ContractibleSpace (f '' A) := H.symm.contractibleSpace
  let : Qh (f '' A) := H.symm.isOpenEmbedding.locallyPathConnectedSpace
  let : SimplyConnectedSpace S := s.dHU.1
  let : Qh S := s.dHU.2
  have hinter : IsConnected (S ∩ f '' A) := by
    rw [inter_comm,kS]
    exact hW.image f (hf.mono hWA)
  exact aaER L s.isCompact.isClosed
    hcompact.isClosed hinter q
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem aaXb
    {E F : Type*} [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = 3)
    {S B b : Set E} {D : Set F} (e : S ≃ₜ frontier D) (he : e.f8)
    (hD : Qe D) (brQ : Convex ℝ D) (a90 : (interior D).Nonempty)
    (cMd : Module.finrank ℝ F = 3)
    (hB : c8 C3 B b) (hSB : S ⊆ interior B) :
    ∃ R : Set E, c8 C3 R S ∧ R ⊆ interior B ∧ frontier R = S := by
  classical
  have erQ : Module.finrank ℝ C3 = Module.finrank ℝ E := by simp [hdim]
  have hBi := hB.aYn erQ
  obtain ⟨_,C,hC,a3t,aYC,H,hH,hHb⟩ := hB
  obtain ⟨f,hf,aeh⟩ := hH
  obtain ⟨g,hg,ag6⟩ := (show H.f8 from ⟨f,hf,aeh⟩).symm
  have hfC (x : E) (hx : x ∈ B) : f x ∈ C := by
    rw [←aeh ⟨x,hx⟩]
    exact (H ⟨x,hx⟩).property
  have hgB (x : C3) (hx : x ∈ C) : g x ∈ B := by
    rw [←ag6 ⟨x,hx⟩]
    exact (H.symm ⟨x,hx⟩).property
  have hgf (x : E) (hx : x ∈ B) : g (f x) = x := by
    rw [←aeh ⟨x,hx⟩,←ag6,H.symm_apply_apply]
  have hfg (x : C3) (hx : x ∈ C) : f (g x) = x := by
    rw [←ag6 ⟨x,hx⟩,←aeh,H.apply_symm_apply]
  have hfi : InjOn f B := by
    intro x hx y hy h
    simpa only [hgf x hx,hgf y hy] using congrArg g h
  have hgi : InjOn g C := by
    intro x hx y hy h
    simpa only [hfg x hx,hfg y hy] using congrArg f h
  have hSsub : S ⊆ B := hSB.trans interior_subset
  have hfs : fF f S := by
    obtain ⟨_,⟨J,hJ,hJs,_⟩,_⟩ := he
    rw [←hJs]
    exact hf.restrict J hJ (hJs.subset.trans hSsub)
  obtain ⟨j,hj,_⟩ := hfs.akI (hfi.mono hSsub)
  have hSC : f '' S ⊆ interior C := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have hfr : f x ∈ frontier C := ⟨subset_closure (hfC x (hSsub hx)),hn⟩
    have hxb : x ∈ b := (hHb ⟨x,hSsub hx⟩).mpr (by rwa [aeh])
    exact ((hBi.subset (hSB hx)).2) hxb
  obtain ⟨K,hK,hKs,bG5⟩ := hg
  have aMn := (hj.symm.trans he).egB
    hD brQ a90 cMd (by simp : Module.finrank ℝ C3 = 3)
    hC a3t aYC hSC K hK hKs
  obtain ⟨U,_,_,_,hUC,hUB,_⟩ := aMn
  have hgC : fF g C := ⟨K,hK,hKs,bG5⟩
  have hR := hUB.aqT hgC (hUC.trans interior_subset) hgi
  have dbh : g '' (f '' S) = S := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      rwa [hgf x (hSsub hx)]
    · intro x hx
      exact ⟨f x,⟨x,hx,rfl⟩,hgf x (hSsub hx)⟩
  rw [dbh] at hR
  refine ⟨g '' closure U,hR,?_,hR.aGR erQ⟩
  rintro _ ⟨x,hx,rfl⟩
  have hxi := hUC hx
  have hxC := interior_subset hxi
  apply hBi.superset
  refine ⟨hgB x hxC,?_⟩
  intro hb
  have hfB := (hHb ⟨g x,hgB x hxC⟩).mp hb
  rw [aeh,hfg x hxC] at hfB
  exact hfB.2 hxi
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
private theorem aaul
    {X : Type*} [Qb X] {D S P N U : Set X}
    (hD : IsClosed D) (l7 : closure (interior D) = D)
    (hne : S.Nonempty) (hSF : S ⊆ frontier D) (hU : IsOpen U) (hSU : S ⊆ U)
    (hcover : U ⊆ S ∪ P ∪ N)
    (hP : IsPreconnected P) (hN : IsPreconnected N)
    (hPF : Disjoint P (frontier D)) (hNF : Disjoint N (frontier D)) :
    (P ⊆ interior D ∧ Disjoint N D) ∨ (N ⊆ interior D ∧ Disjoint P D) := by
  obtain ⟨x,hx⟩ := hne
  have hxF := hSF hx
  have an3 : x ∈ closure (interior D) := l7.symm ▸ hD.frontier_subset hxF
  obtain ⟨y,hyU,aB5⟩ := mem_closure_iff.mp an3 U hU (hSU hx)
  have e0O : x ∈ closure Dᶜ := by
    rw [frontier_eq_closure_inter_closure] at hxF
    exact hxF.2
  obtain ⟨z,hzU,byN⟩ := mem_closure_iff.mp e0O U hU (hSU hx)
  have hy : y ∈ P ∪ N := by
    rcases hcover hyU with (hf | hp) | hn
    · exact ((hSF hf).2 aB5).elim
    · exact Or.inl hp
    · exact Or.inr hn
  have hz : z ∈ P ∪ N := by
    rcases hcover hzU with (hf | hp) | hn
    · exact (byN (hD.frontier_subset (hSF hf))).elim
    · exact Or.inl hp
    · exact Or.inr hn
  rcases Poincare.Topology.dXM hP hD hPF with hPi | hPo
  · rcases Poincare.Topology.dXM hN hD hNF with hNi | hNo
    · exact (byN (interior_subset (hz.elim (fun h => hPi h) (fun h => hNi h)))).elim
    · exact Or.inl ⟨hPi,hNo⟩
  · rcases Poincare.Topology.dXM hN hD hNF with hNi | hNo
    · exact Or.inr ⟨hNi,hPo⟩
    · exact (hy.elim (fun h => disjoint_left.mp hPo h (interior_subset aB5))
        (fun h => disjoint_left.mp hNo h (interior_subset aB5))).elim
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
theorem oG.aatH
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qa X V3} {R D S T V : Set X}
    (s : oG e S) (hR : Qe R) (he : j3 e R)
    (hSR : S ⊆ interior R) (hD : j3 e D)
    (cW : frontier D = S ∪ T) (hT : IsClosed T) (hST : Disjoint S T)
    (hV : IsOpen V) (hSV : S ⊆ V) :
    ∃ (t : Finset R) (F : X → (t → ℝ × V3))
      (N : SimplicialComplex ℝ (t → ℝ × V3))
      (HB : N.space ≃ₜ S) (c : (t → ℝ × V3) × ℝ → X) (ε : ℝ) (positive : Bool),
      Qf F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      InjOn F R ∧ N.space = F '' S ∧ N.faces.Finite ∧
      e5 e c (N.space ×ˢ I) ∧
      Topology.IsEmbedding (fun z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)) => c z) ∧
      (∀ x : N.space, c ((x : t → ℝ × V3),0) = HB x) ∧
      (∀ z : (N.space ×ˢ I : Set ((t → ℝ × V3) × ℝ)), c z ∈ S ↔ z.1.2 = 0) ∧
      0 < ε ∧ ε ≤ 1 / 2 ∧
      MapsTo c (N.space ×ˢ Icc (-ε) ε) (V ∩ Tᶜ ∩ interior R) ∧
      (∀ η : ℝ, 0 < η → η ≤ ε → IsOpen (c '' (N.space ×ˢ Ioo (-η) η))) ∧
      Disjoint (c '' (N.space ×ˢ (if positive then Ioc 0 ε else Ico (-ε) 0))) D ∧
      (c '' (N.space ×ˢ (if positive then Ico (-ε) 0 else Ioc 0 ε))) ⊆ interior D ∧
      (c '' (N.space ×ˢ (if positive then Icc 0 ε else Icc (-ε) 0))) ∩ D = S := by
  have mFV : S ⊆ V ∩ Tᶜ := fun x hx =>
    ⟨hSV hx,fun hxT => disjoint_left.mp hST hx hxT⟩
  obtain ⟨t,F,N,HB,c,hFc,hF,hFi,hNF,hN,hc,hci,_,hc0,hcz,ε,hε,au7,cQ,hopen⟩ :=
    s.gQ3 hR he hSR (hV.inter hT.isOpen_compl) mFV
  let A := N.space
  let E := t → ℝ × V3
  let P := c '' (A ×ˢ Ioc 0 ε)
  let M := c '' (A ×ˢ Ico (-ε) 0)
  let O := c '' (A ×ˢ Ioo (-ε) ε)
  have hsub : A ×ˢ Icc (-ε) ε ⊆ A ×ˢ I :=
    prod_mono subset_rfl (Icc_subset_Icc (by linarith) (by linarith))
  have aFO : A ×ˢ Ioc 0 ε ⊆ A ×ˢ Icc (-ε) ε :=
    prod_mono subset_rfl (fun x hx => ⟨by linarith [hx.1],hx.2⟩)
  have coV : A ×ˢ Ico (-ε) 0 ⊆ A ×ˢ Icc (-ε) ε :=
    prod_mono subset_rfl (fun x hx => ⟨hx.1,by linarith [hx.2]⟩)
  have hAc : IsConnected A := isConnected_iff_connectedSpace.mpr
    (HB.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp s.isConnected))
  have hSO : S ⊆ O := by
    intro x hx
    refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,by linarith, hε⟩,?_⟩
    exact (hc0 _).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩))
  have hcover : O ⊆ S ∪ P ∪ M := by
    rintro x ⟨z,hz,rfl⟩
    rcases lt_trichotomy z.2 0 with hn | heq | hp
    · exact Or.inr ⟨z,⟨hz.1,hz.2.1.le,hn⟩,rfl⟩
    · exact Or.inl (Or.inl ((hcz ⟨z,hsub ⟨hz.1,hz.2.1.le,hz.2.2.le⟩⟩).mpr heq))
    · exact Or.inl (Or.inr ⟨z,⟨hz.1,hp,hz.2.2.le⟩,rfl⟩)
  have hPF : Disjoint P (frontier D) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hxF
    rcases cW.subset hxF with hxS | hxT
    · exact hz.2.1.ne' ((hcz ⟨z,hsub (aFO hz)⟩).mp hxS)
    · exact (cQ (aFO hz)).1.2 hxT
  have hMF : Disjoint M (frontier D) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,rfl⟩ hxF
    rcases cW.subset hxF with hxS | hxT
    · exact hz.2.2.ne ((hcz ⟨z,hsub (coV hz)⟩).mp hxS)
    · exact (cQ (coV hz)).1.2 hxT
  have ao6 := aaul hD.closed hD.aJn
    s.isConnected.nonempty (fun x hx => cW.symm.subset (Or.inl hx)) (hopen ε hε le_rfl)
    hSO hcover ((hAc.isPreconnected.prod isPreconnected_Ioc).image c
      (hc.continuousOn.mono (aFO.trans hsub)))
    ((hAc.isPreconnected.prod isPreconnected_Ico).image c
      (hc.continuousOn.mono (coV.trans hsub))) hPF hMF
  obtain ⟨positive,hout,hin⟩ : ∃ positive : Bool,
      Disjoint (c '' (A ×ˢ (if positive then Ioc 0 ε else Ico (-ε) 0))) D ∧
      (c '' (A ×ˢ (if positive then Ico (-ε) 0 else Ioc 0 ε))) ⊆ interior D := by
    rcases ao6 with ⟨hp,hm⟩ | ⟨hm,hp⟩
    · exact ⟨false,hm,hp⟩
    · exact ⟨true,hp,hm⟩
  refine ⟨t,F,N,HB,c,ε,positive,hFc,hF,hFi,hNF,hN,hc,hci,hc0,hcz,hε,au7,
    cQ,hopen,hout,hin,?_⟩
  apply Subset.antisymm
  · rintro x ⟨⟨z,hz,rfl⟩,hzD⟩
    by_cases hz0 : z.2 = 0
    · have aP5 : z ∈ A ×ˢ I := hsub ⟨hz.1,by
        cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz <;>
          constructor <;> linarith [hz.2.1,hz.2.2]⟩
      exact (hcz ⟨z,aP5⟩).mpr hz0
    · apply False.elim
      apply disjoint_left.mp hout _ hzD
      refine ⟨z,⟨hz.1,?_⟩,rfl⟩
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz ⊢
      · exact ⟨hz.2.1,lt_of_le_of_ne hz.2.2 hz0⟩
      · exact ⟨lt_of_le_of_ne hz.2.1 (Ne.symm hz0),hz.2.2⟩
  · intro x hx
    refine ⟨?_,hD.closed.frontier_subset (cW.symm.subset (Or.inl hx))⟩
    refine ⟨((HB.symm ⟨x,hx⟩ : E),0),⟨(HB.symm ⟨x,hx⟩).property,?_⟩,
      (hc0 _).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x,hx⟩))⟩
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;> constructor <;> linarith
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "Source" => SProd.sprod Disk (Icc (-1 : ℝ) 1)
theorem aaSg
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (hP : MapsTo P.map Source (g '' K.space)) :
    ∃ f : V2 × ℝ → E, fF f Source ∧ InjOn f Source ∧
      MapsTo f Source K.space ∧ (∀ z ∈ Source, g (f z) = P.map z) ∧
      (∀ A : Set (V2 × ℝ), A ⊆ Source → f '' A = K.space ∩ g ⁻¹' (P.map '' A)) ∧
      ∀ b : Bool,
        let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
        let t := if b then (1/2 : ℝ) else -(1/2)
        let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
        c8 V2 (f '' C) (f '' (Rim ×ˢ {t})) ∧
          c8 V2 (f '' (Disk ×ˢ {t})) (f '' (Rim ×ˢ {t})) ∧
          ∃ H : (f '' C) ≃ₜ (f '' (Disk ×ˢ {t})), H.f8 ∧
            ∀ x : (f '' C), (x : E) ∈ f '' (Rim ×ˢ {t}) → (H x : E) = x := by
  obtain ⟨f,hf,hfi,hfK,hfg,o7⟩ := P.aaSh he K hK hg hgi hP
  refine ⟨f,hf,hfi,hfK,hfg,o7,?_⟩
  intro b
  let I := if b then Icc (0 : ℝ) (1/2) else Icc (-(1/2 : ℝ)) 0
  let t := if b then (1/2 : ℝ) else -(1/2)
  let C := (Disk ×ˢ {(0 : ℝ)}) ∪ (Rim ×ˢ I)
  obtain ⟨hC,_,_,_,H,hH,auH,_⟩ := P.qXa b
  have aBf : C ⊆ Source := by
    rintro ⟨x,u⟩ (⟨hx,hu⟩ | ⟨hx,hu⟩)
    · exact ⟨hx,by rw [show u = 0 from hu]; norm_num⟩
    · refine ⟨sphere_subset_closedBall hx,?_⟩
      cases b <;> dsimp [I] at hu <;> constructor <;> linarith [hu.1,hu.2]
  have aFL : c8 V2 (Disk ×ˢ {t}) (Rim ×ˢ {t}) :=
    arl.prod_singleton t
  have mMl : Disk ×ˢ {t} ⊆ Source := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    refine ⟨hx,?_⟩
    rw [show u = t from hu]
    cases b <;> norm_num [t]
  have hfC : fF f C := by
    obtain ⟨A,_,hA,hAs,_,_⟩ := hC.aN8
    change A.space = C at hAs
    rw [←hAs]
    exact hf.restrict A hA (hAs.subset.trans aBf)
  have qXb : fF f (Disk ×ˢ {t}) := by
    obtain ⟨A,_,hA,hAs,_,_⟩ := aFL.aN8
    rw [←hAs]
    exact hf.restrict A hA (hAs.subset.trans mMl)
  obtain ⟨A,hA,a53⟩ := hfC.akI (hfi.mono aBf)
  obtain ⟨B,hB,a2K⟩ := qXb.akI (hfi.mono mMl)
  let G := A.symm.trans (H.trans B)
  have hG : G.f8 := hA.symm.trans (hH.trans hB)
  refine ⟨hC.image hfC (hfi.mono aBf),aFL.image qXb (hfi.mono mMl),G,hG,?_⟩
  intro x hx
  obtain ⟨z,hz,hzx⟩ := hx
  have hzC : z ∈ C := hC.1 hz
  have hAz : A ⟨z,hzC⟩ = x := Subtype.ext ((a53 _).trans hzx)
  have cJ3 : A.symm x = ⟨z,hzC⟩ := by rw [←hAz,A.symm_apply_apply]
  change (B (H (A.symm x)) : E) = x
  rw [a2K,cJ3,auH ⟨z,hzC⟩ hz]
  exact hzx
end PoincareMT.aY.uY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaRH
    {X E A ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qc A] [Qd ℝ A] [FiniteDimensional ℝ A]
    {e : ι → Qa X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {T : Set E} (hTK : T ⊆ K.space)
    {D q : Set A} {p : A → X} {S : Set X}
    (hD : c8 (ℝ × ℝ) D q)
    (hp : e5 e p D) (hpi : InjOn p D)
    (hpT : p '' D ⊆ g '' T) (kZ : (p '' D) ∩ S = p '' q) :
    ∃ d r : Set E, c8 (ℝ × ℝ) d r ∧ d ⊆ T ∧
      g '' d = p '' D ∧ g '' r = p '' q ∧ d ∩ g ⁻¹' S = r ∧
      d = K.space ∩ g ⁻¹' (p '' D) ∧ r = K.space ∩ g ⁻¹' (p '' q) := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.adC hK)
  let H := hg.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hgi x.property y.property h)) |>.isEmbedding.toHomeomorph
  let pr : K.space ≃ₜ (g '' K.space) :=
    H.trans (Homeomorph.setCongr (image_eq_range g K.space).symm)
  have hpK : MapsTo p D (g '' K.space) :=
    fun z hz => image_mono hTK (hpT (mem_image_of_mem p hz))
  let f : A → E := fun z => if hz : z ∈ D then pr.symm ⟨p z,hpK hz⟩ else 0
  have aeh (z : D) : f z = (pr.symm ⟨p z,hpK z.property⟩ : E) := by
    simp only [f,dif_pos z.property]
  have hfK : MapsTo f D K.space := by
    intro z hz
    rw [aeh ⟨z,hz⟩]
    exact (pr.symm ⟨p z,hpK hz⟩).property
  have hvalue (z : A) (hz : z ∈ D) : g (f z) = p z := by
    rw [aeh ⟨z,hz⟩]
    exact congrArg Subtype.val (pr.apply_symm_apply ⟨p z,hpK hz⟩)
  have hfc : Qg f D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc := continuous_subtype_val.comp (pr.symm.continuous.comp
      (hp.continuousOn.domRestrict.subtype_mk (fun z => hpK z.property)))
    convert hc using 1
    funext z
    exact aeh z
  obtain ⟨M,_,hM,hMs,_,_⟩ := hD.aN8
  have hf : fF f D := by
    rw [←hMs]
    exact hg.a4T he hgi M hM
      (hfc.mono hMs.subset) (fun z hz => hfK (hMs.subset hz))
      ((hp.restrict_finite M hM hMs.subset).congr (fun z hz => (hvalue z (hMs.subset hz)).symm))
  have hfi : InjOn f D := by
    intro z hz w hw heq
    exact hpi hz hw ((hvalue z hz).symm.trans ((congrArg g heq).trans (hvalue w hw)))
  have hsource (U : Set A) (hUD : U ⊆ D) :
      f '' U = K.space ∩ g ⁻¹' (p '' U) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hfK (hUD hz),⟨z,hz,(hvalue z (hUD hz)).symm⟩⟩
    · rintro x ⟨hx,z,hz,hzx⟩
      exact ⟨z,hz,hgi (hfK (hUD hz)) hx ((hvalue z (hUD hz)).trans hzx)⟩
  have himage (U : Set A) (hUD : U ⊆ D) : g '' (f '' U) = p '' U := by
    rw [←image_comp]
    exact image_congr (fun z hz => hvalue z (hUD hz))
  refine ⟨f '' D,f '' q,hD.image hf hfi,?_,himage D Subset.rfl,himage q hD.1,?_,
    hsource D Subset.rfl,hsource q hD.1⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,hxz⟩ := hpT (mem_image_of_mem p hz)
    exact hgi (hTK hx) (hfK hz) (hxz.trans (hvalue z hz).symm) ▸ hx
  · rw [hsource D Subset.rfl,hsource q hD.1,←kZ,preimage_inter]
    ext x
    simp only [mem_inter_iff,mem_preimage]
    tauto
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : P2) 1
local notation "rim" => sphere (0 : P2) 1
theorem oG.aaSR
    {X E ι κ : Type*} [Qb X] [T2Space X] [Finite κ]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {e : ι → Qa X V3} {S T R V : Set X}
    (s : oG e S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) {g : E → X}
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (n : κ → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, (P i).vH)
    (hPi : ∀ i, Function.Injective (P i))
    (hPK : ∀ i, (P i).boundary ℝ ⊆ K.space)
    (hdis : Pairwise fun i j => Disjoint (g '' (P i).boundary ℝ) (g '' (P j).boundary ℝ))
    (hR : IsClosed R) (cW : (⋃ i, g '' (P i).boundary ℝ) = T ∩ frontier R)
    (hST : S ⊆ T) (j : κ) (hPS : g '' (P j).boundary ℝ ⊆ S)
    (hV : IsOpen V) (hrV : g '' (P j).boundary ℝ ⊆ V)
    (as2 : ((g '' (P j).boundary ℝ) ∩ closure (S ∩ interior R)).Nonempty) :
    ∃ (a : ℝ) (f : P2 → X) (E : Set X),
      0 < a ∧ a < 1 ∧ e5 e f D ∧ InjOn f D ∧
      MapsTo f D S ∧ f '' rim = g '' (P j).boundary ℝ ∧ IsClosed E ∧
      (f '' D) ∪ E = S ∧ (f '' D) ∩ E = f '' rim ∧
      f '' {x : P2 | ‖x‖ ∈ Icc a 1} ⊆ V ∧
      f '' {x : P2 | ‖x‖ ∈ Icc a 1} ⊆ R ∧
      (f '' {x : P2 | ‖x‖ ∈ Icc a 1}) \ (f '' rim) ⊆ interior R ∧
      (((g '' (P j).boundary ℝ) ∩ closure (S ∩ Rᶜ)).Nonempty →
        ∀ C : Set X, IsPreconnected C → C ⊆ S → C ⊆ R →
          (C ∩ g '' (P j).boundary ℝ).Nonempty → C ⊆ f '' D) := by
  classical
  let curve := fun i => g '' (P i).boundary ℝ
  have c87 (i) : IsClosed (curve i) :=
    ((P i).bJ6.image_of_continuousOn
      (hg.continuousOn.mono (hPK i))).isClosed
  let O := V ∩ (⋃ i : {i : κ // i ≠ j}, curve i)ᶜ
  have hO : IsOpen O := hV.inter
    (isClosed_iUnion_of_finite (fun i : {i : κ // i ≠ j} => c87 i)).isOpen_compl
  have hrO : curve j ⊆ O := by
    intro x hx
    refine ⟨hrV hx,?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hdis i.property) hi hx
  have bx9 : curve j ⊆ frontier R := fun x hx =>
    (cW.subset (mem_iUnion.mpr ⟨j,hx⟩)).2
  have aZ6 : (S ∩ O) ∩ frontier R ⊆ curve j := by
    rintro x ⟨⟨hxS,xQ⟩,ag8⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cW.symm.subset ⟨hST hxS,ag8⟩)
    by_cases hij : i = j
    · subst i
      exact hi
    · exact False.elim (xQ.2 (mem_iUnion.mpr ⟨⟨i,hij⟩,hi⟩))
  have aaTp := as2
  obtain ⟨x,_,an3⟩ := aaTp
  obtain ⟨p,hpS,hpR⟩ := (show (closure (S ∩ interior R)).Nonempty from ⟨x,an3⟩).of_closure
  have aSL : p ∉ curve j := fun hp => (bx9 hp).2 hpR
  let J := (P j).aSn (hP j)
  have hJ := (P j).bew (hP j)
  have hJs : J.space = (P j).boundary ℝ := (P j).a69 (hP j)
  have hgP : e5 e g ((P j).boundary ℝ) := by
    rw [←hJs]
    exact hg.restrict_finite J hJ (hJs.subset.trans (hPK j))
  obtain ⟨m,Q,d,_,_,hd,oL,hinter,lW⟩ :=
    s.mLZ he (P j) (hP j) (hPi j) hgP
      (hgi.mono (hPK j)) hPS ⟨p,hpS⟩ aSL
  obtain ⟨a,f,E,ha,ha1,hf,hfi,hfS,hfr,hE,oL,hinter,hfO,hfR,hfin,bSo⟩ :=
    s.aaSJ d hd oL hinter hR hO
      (by rw [lW]; exact hrO) (by rw [lW]; exact bx9)
      (by rw [lW]; exact aZ6) (by rw [lW]; exact as2)
  refine ⟨a,f,E,ha,ha1,hf,hfi,hfS,hfr.trans lW,hE,oL,hinter,
    hfO.trans inter_subset_left,hfR,hfin,?_⟩
  simpa only [lW] using bSo
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "R0" => p7 (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem aa8.cWY
    {E ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3} {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {u : E → X0} (hu : e5 e u K.space) :
    e5 d (fun x => q5 phi (u x)) K.space := by
  let q : E → R0 := fun x => ⟨u x, by rw [br7]; trivial⟩
  have hq : Qg q K.space :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hu.continuousOn
  have hcomp := jw.duM K hK q hq hu
    (fun _ _ => mem_univ _)
  apply hcomp.congr
  intro x hx
  change afz.symm
    (phi (aoO (Fin 0) (Fin 3) L0 (q x))) = _
  rw [← gdk (q x)]
  rfl
open Classical in
theorem ab9Z
    {E ι κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {e : ι → Qa X0 V3}
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {c : E × ℝ → X0}
    (hc : e5 e c (L.space ×ˢ Icc (-1 : ℝ) 1))
    {delta r : ℝ} (hdelta : 0 < delta) (b9Q : delta ≤ 1) (hr : 0 ≤ r)
    (a b : C0)
    (ae0 : ∀ x ∈ L.space,
      rG phi (c (x, 0)) ∈ ({a, b} : Set C0)) :
    e5 d
      (fun z => bzv
        ((if rG phi (c (z.1, 0)) = a then 1 else -1) *
            aH4.displacement r z.2,
          q5 phi (c (z.1, aH4.height r z.2))))
      (L.space ×ˢ Icc (-delta) delta) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨K, hK, btX⟩ := L.bJ0 hL
    (show -delta < delta by linarith)
  have hu : fF (fun z : E × ℝ => z.1) K.space :=
    (K.wY
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap).afb hK
  have ht : fF (fun z : E × ℝ => z.2) K.space :=
    (K.wY
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap).afb hK
  have bJg := aH4.ab90 hu ht r
  have hmap : MapsTo (fun z : E × ℝ => (z.1, aH4.height r z.2))
      K.space (L.space ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz
    have hz' := btX.subset hz
    have hh : aH4.height r z.2 ∈ Icc (-delta) delta := by
      simpa only [aH4.nbE] using
        aH4.gYr (s := 1) hr (by norm_num) hz'.2
    exact ⟨hz'.1, by linarith [hh.1], hh.2.trans b9Q⟩
  have hsource := hc.afH K hK bJg hmap
  have hY := jw.cWY K hK hsource
  let label : E × ℝ → C0 := fun z => rG phi (c (z.1, 0))
  have hzero : MapsTo (fun z : E × ℝ => (z.1, (0 : ℝ)))
      K.space (L.space ×ˢ Icc (-1 : ℝ) 1) := by
    intro z hz
    exact ⟨(btX.subset hz).1, by norm_num⟩
  have agN : Qg label K.space :=
    (rG phi).continuous.comp_continuousOn
      (hc.continuousOn.comp
        (continuous_fst.prodMk continuous_const).continuousOn hzero)
  have rtJ : MapsTo label K.space ({a, b} : Set C0) := by
    intro z hz
    exact ae0 z.1 (btX.subset hz).1
  let J : C0 → SimplicialComplex ℝ (E × ℝ) := fun v =>
    K.ayT {z | label z = v}
  have hJ (v : C0) : (J v).faces.Finite := K.bUR _ hK
  have a1w (v : C0) : (J v).space = K.space ∩ label ⁻¹' {v} :=
    K.i0d agN
      ((finite_singleton b).insert a) rtJ v
  let w : E × ℝ → ℝ := fun z =>
    (if label z = a then 1 else -1) * aH4.displacement r z.2
  have fyr (v : C0) : fF w (J v).space := by
    have htJ := ht.restrict (J v) (hJ v) (fun z hz => ((a1w v).subset hz).1)
    have hs := aH4.ab91
      htJ r (if v = a then 1 else -1)
    apply hs.congr
    intro z hz
    have hv : label z = v := ((a1w v).subset hz).2
    dsimp only [w]
    rw [hv]
  have hcover : K.space = (J a).space ∪ (J b).space :=
    K.ab1i agN a b rtJ
  have hw : fF w K.space := by
    rw [hcover]
    exact (fyr a).union (fyr b) K hK hcover
  simpa only [btX, w, label, Function.comp_def] using
    hd.m9q hY hw
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.achw
    (P : uY e R j) (he : j3 e R)
    {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) (htu : t ≠ u) (z : D) :
    ∃ G : Qa X C3,
      P.slice t z ∈ G.source ∧ G (P.slice t z) = 0 ∧ Convex ℝ G.target ∧
      Disjoint G.source (P.slice u '' D) ∧
      (∀ i,
        k7 ((e i).symm.trans G) ((e i).symm.trans G).source ∧
        k7 (G.symm.trans (e i)) (G.symm.trans (e i)).source) ∧
      ((G.source ⊆ interior R ∧
        ∀ x ∈ G.source, x ∈ P.slice t '' D ↔ (G x).2 = 0) ∨
       ((∀ x ∈ G.source, x ∈ R ↔ 0 ≤ (G x).1.1) ∧
        ∀ x ∈ G.source, x ∈ P.slice t '' D ↔ 0 ≤ (G x).1.1 ∧ (G x).2 = 0)) := by
  obtain ⟨H, hzH, _, hHz, lV, hpair⟩ := P.achr he ht z
  have abZ : IsClosed (P.slice u '' D) :=
    ((isCompact_closedBall (0 : V2) 1).image_of_continuousOn
      (P.gSy hu).continuousOn).isClosed
  have gS1 : P.slice t z ∉ P.slice u '' D :=
    fun hx => disjoint_left.mp (P.achK ht hu htu)
      ⟨z, z.property, rfl⟩ hx
  obtain ⟨G, hzG, hGz, hcv, hGs, hGt, hdis, hvalue, hinv⟩ :=
    H.eBu hzH hHz abZ gS1
  have dXR (i : ι) :
      k7 ((e i).symm.trans G) ((e i).symm.trans G).source ∧
      k7 (G.symm.trans (e i)) (G.symm.trans (e i)).source := by
    constructor
    · have h := (lV i).1.mono ((e i).symm.trans G).open_source
        (fun _ hx => ⟨hx.1, hGs hx.2⟩)
      apply h.congr
      intro x _
      change H ((e i).symm x) = G ((e i).symm x)
      exact (hvalue _).symm
    · have h := (lV i).2.mono (G.symm.trans (e i)).open_source (by
        intro x hx
        refine ⟨hGt hx.1, ?_⟩
        change H.symm x ∈ (e i).source
        rw [← hinv x]
        exact hx.2)
      apply h.congr
      intro x _
      change (e i) (H.symm x) = (e i) (G.symm x)
      rw [hinv x]
  refine ⟨G, hzG, hGz, hcv, hdis, dXR, ?_⟩
  rcases hpair with ⟨lU, hcap⟩ | ⟨wD, hcap⟩
  · left
    refine ⟨hGs.trans lU, ?_⟩
    intro x hx
    rw [hvalue x]
    exact hcap x (hGs hx)
  · right
    constructor
    · intro x hx
      rw [hvalue x]
      exact wD x (hGs hx)
    · intro x hx
      rw [hvalue x]
      exact hcap x (hGs hx)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
private theorem rwD {c a b t : ℝ}
    (ha : c ≤ a) (hb : b < c + 4 * 16) (ht : t ∈ Ico c (c + 4 * 16)) :
    (t : C0) ∈ AddCircle.nV (4 * 16) a b ↔ t ∈ Icc a b := by
  constructor
  · rintro ⟨s, hs, hst⟩
    have hsI : s ∈ Ico c (c + 4 * 16) :=
      ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hsI ht).mp hst
    exact heq ▸ hs
  · intro ht'
    exact ⟨t, ht', rfl⟩
theorem aa8.ab2i {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + 4 * 16)
    (cW : frontier (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)}) :
    let R := rG phi ⁻¹' AddCircle.nV (4 * 16) a b
    ∃ (f : X0 → ℝ) (U : Set X0), IsOpen U ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, rG phi x = (a : C0) + (f x : C0)) ∧
      (∀ x ∈ U, x ∈ interior R ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier R ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ R, rG phi x ≠ (b : C0) → x ∈ U := by
  intro R
  let q := rG phi
  let C := AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) c
  let W := q ⁻¹' C.target
  let f := fun x => C.symm (q x) - a
  have hW : IsOpen W := C.open_target.preimage q.continuous
  have hfc : ContinuousOn f W :=
    (C.symm.continuousOn.comp q.continuous.continuousOn (fun _ hx => hx)).sub continuousOn_const
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X0) (hx : x ∈ W) : C.symm (q x) ∈ Ioo c (c + 4 * 16) := by
    simpa only [C, AddCircle.openPartialHomeomorphCoe_source] using C.map_target hx
  have bvm (x : X0) (hx : x ∈ W) : ((C.symm (q x) : ℝ) : C0) = q x := C.right_inv hx
  have haI : a ∈ Ico c (c + 4 * 16) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + 4 * 16) := ⟨by linarith, by linarith⟩
  have hsign (x : X0) (hx : x ∈ U) :
      (x ∈ R ↔ 0 ≤ f x) ∧ (x ∈ frontier R ↔ f x = 0) := by
    have hs := hrep x hx.1
    have hsI : C.symm (q x) ∈ Ico c (c + 4 * 16) := ⟨hs.1.le, by linarith [hs.2]⟩
    have hsb : C.symm (q x) < b := by
      have h := hx.2.2
      change C.symm (q x) - a < b - a at h
      linarith
    have dGK : x ∈ R ↔ 0 ≤ f x := by
      change q x ∈ AddCircle.nV (4 * 16) a b ↔ 0 ≤ C.symm (q x) - a
      conv_lhs => rw [← bvm x hx.1,
        rwD ha.le hb ⟨hs.1.le, hs.2⟩]
      exact ⟨fun h => sub_nonneg.mpr h.1, fun h => ⟨sub_nonneg.mp h, hsb.le⟩⟩
    refine ⟨dGK, ?_⟩
    rw [cW]
    change q x = (a : C0) ∨ q x = (b : C0) ↔ C.symm (q x) - a = 0
    conv_lhs => rw [← bvm x hx.1,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_right hsb.ne),
      fun h => Or.inl (sub_eq_zero.mp h)⟩
  refine ⟨f, U, hU, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := jw.i0N hd c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ a
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr (fun _ _ => rfl)
  · intro x hx
    rw [← bvm x hx.1]
    change ((C.symm (q x) : ℝ) : C0) = (a : C0) + ((C.symm (q x) - a : ℝ) : C0)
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
  · intro x hx hxb
    obtain ⟨t, ht, htq⟩ := hx
    have htC : t ∈ C.source := by
      change c < t ∧ t < c + 4 * 16
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      change q x ∈ C.target
      rw [← htq]
      exact C.map_source htC
    have hft : f x = t - a := by
      change C.symm (q x) - a = t - a
      rw [← htq]
      exact congrArg (fun t : ℝ => t - a) (C.left_inv htC)
    have htb : t < b := lt_of_le_of_ne ht.2 (fun h => hxb (htq.symm.trans (congrArg (fun t : ℝ => (t : C0)) h)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.1]
theorem aa8.ab2e {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {c a b : ℝ} (ha : c < a) (hab : a < b) (hb : b < c + 4 * 16)
    (cW : frontier (rG phi ⁻¹' AddCircle.nV (4 * 16) a b) =
      rG phi ⁻¹' {(a : C0), (b : C0)}) :
    let R := rG phi ⁻¹' AddCircle.nV (4 * 16) a b
    ∃ (f : X0 → ℝ) (U : Set X0), IsOpen U ∧ ContinuousOn f U ∧
      (∀ i, k7 (f ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' U)) ∧
      (∀ x ∈ U, rG phi x = (b : C0) - (f x : C0)) ∧
      (∀ x ∈ U, x ∈ interior R ↔ 0 < f x) ∧
      (∀ x ∈ U, x ∈ frontier R ↔ f x = 0) ∧
      (∀ x ∈ U, |f x| < b - a) ∧
      ∀ x ∈ R, rG phi x ≠ (a : C0) → x ∈ U := by
  intro R
  let q := rG phi
  let C := AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) c
  let W := q ⁻¹' C.target
  let f := fun x => b - C.symm (q x)
  have hW : IsOpen W := C.open_target.preimage q.continuous
  have hfc : ContinuousOn f W :=
    continuousOn_const.sub
      (C.symm.continuousOn.comp q.continuous.continuousOn (fun _ hx => hx))
  let U := W ∩ f ⁻¹' Ioo (-(b - a)) (b - a)
  have hU : IsOpen U := hfc.isOpen_inter_preimage hW isOpen_Ioo
  have hrep (x : X0) (hx : x ∈ W) : C.symm (q x) ∈ Ioo c (c + 4 * 16) := by
    simpa only [C, AddCircle.openPartialHomeomorphCoe_source] using C.map_target hx
  have bvm (x : X0) (hx : x ∈ W) : ((C.symm (q x) : ℝ) : C0) = q x := C.right_inv hx
  have haI : a ∈ Ico c (c + 4 * 16) := ⟨ha.le, by linarith⟩
  have hbI : b ∈ Ico c (c + 4 * 16) := ⟨by linarith, by linarith⟩
  have hsign (x : X0) (hx : x ∈ U) :
      (x ∈ R ↔ 0 ≤ f x) ∧ (x ∈ frontier R ↔ f x = 0) := by
    have hs := hrep x hx.1
    have hsI : C.symm (q x) ∈ Ico c (c + 4 * 16) := ⟨hs.1.le, by linarith [hs.2]⟩
    have hsa : a < C.symm (q x) := by
      have h := hx.2.2
      change b - C.symm (q x) < b - a at h
      linarith
    have dGK : x ∈ R ↔ 0 ≤ f x := by
      change q x ∈ AddCircle.nV (4 * 16) a b ↔ 0 ≤ b - C.symm (q x)
      conv_lhs => rw [← bvm x hx.1,
        rwD ha.le hb ⟨hs.1.le, hs.2⟩]
      exact ⟨fun h => sub_nonneg.mpr h.2, fun h => ⟨hsa.le, sub_nonneg.mp h⟩⟩
    refine ⟨dGK, ?_⟩
    rw [cW]
    change q x = (a : C0) ∨ q x = (b : C0) ↔ b - C.symm (q x) = 0
    conv_lhs => rw [← bvm x hx.1,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI haI,
      AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hbI]
    exact ⟨fun h => sub_eq_zero.mpr (h.resolve_left hsa.ne').symm,
      fun h => Or.inr (sub_eq_zero.mp h).symm⟩
  refine ⟨f, U, hU, hfc.mono inter_subset_left, ?_, ?_, ?_,
    fun x hx => (hsign x hx).2, fun x hx => abs_lt.mpr hx.2, ?_⟩
  · intro i
    have hlocal := jw.i0N hd c i
    let ell : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ b - ContinuousAffineMap.id ℝ ℝ
    have h := (adV ell isOpen_univ).comp hlocal
    rw [preimage_univ, inter_univ] at h
    have hUi : IsOpen ((e i).target ∩ (e i).symm ⁻¹' U) :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    exact (h.mono hUi (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr (fun _ _ => rfl)
  · intro x hx
    rw [← bvm x hx.1]
    change ((C.symm (q x) : ℝ) : C0) = (b : C0) - ((b - C.symm (q x) : ℝ) : C0)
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
  · intro x hx hxa
    obtain ⟨t, ht, htq⟩ := hx
    have htC : t ∈ C.source := by
      change c < t ∧ t < c + 4 * 16
      constructor <;> linarith [ht.1, ht.2]
    have hxW : x ∈ W := by
      change q x ∈ C.target
      rw [← htq]
      exact C.map_source htC
    have hft : f x = b - t := by
      change b - C.symm (q x) = b - t
      rw [← htq]
      exact congrArg (fun t : ℝ => b - t) (C.left_inv htC)
    have hat : a < t := lt_of_le_of_ne ht.1 (fun h =>
      hxa (htq.symm.trans (congrArg (fun t : ℝ => (t : C0)) h.symm)))
    refine ⟨hxW, ?_⟩
    change f x ∈ Ioo (-(b - a)) (b - a)
    rw [hft]
    constructor <;> linarith [ht.2]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem gbs (p : (T.marked 2).vertices)
    (w : ℝ) (hw : w ≠ 0) :
    ∃ (boundary : Bool) (g : (T.index → ℝ × V3) → C3),
      (T.aiQ p).n9 g ∧ InjOn g (T.aiQ p).space ∧
      g p = 0 ∧ (0 : C3) ∈ interior (g '' (T.aiQ p).space) ∧
      (∀ x, (g x).2 = w * (T.chart (T.aS5 p) (T.inverse x)).2) ∧
      (∀ x ∈ (T.aiQ p).space,
        x ∈ (T.marked 0).space ↔ (boundary = true → 0 ≤ (g x).1.1)) ∧
      (∀ x ∈ (T.aiQ p).space,
        x ∈ (T.marked 2).space ↔
          (boundary = true → 0 ≤ (g x).1.1) ∧ (g x).2 = 0) ∧
      ∀ x ∈ (T.aiQ p).space,
        x ∈ (T.marked 1).space ↔ boundary = true ∧ (g x).1.1 = 0 := by
  classical
  let N := T.aiQ p
  let H := T.chart (T.aS5 p)
  obtain ⟨_, hpN, _, hNS, f, hf, hfi, hfp, hint, zF⟩ :=
    T.dhH p
  have hpH : (T.inverse p : X) ∈ H.source := hNS (N.vertices_subset_space hpN)
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.space :=
    T.e4X p (N.vertices_subset_space hpN)
  have hpD : (T.inverse p : X) ∈ j '' closedBall (0 : V2) 1 :=
    (T.gX5 hpK).mpr ((T.marked 2).vertices_subset_space p.property)
  have hpzero : (H (T.inverse p)).2 = 0 := by
    rcases T.duS (T.aS5 p) with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact (hd _ hpH).mp hpD
    · exact ((hd _ hpH).mp hpD).2
  let S : C3 ≃L[ℝ] C3 :=
    ((LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ w hw)).toContinuousLinearEquiv
  let g : (T.index → ℝ × V3) → C3 := fun x => S (f x)
  have hg : N.n9 g := hf.postcomp S.toContinuousLinearMap.toContinuousAffineMap
  have hgi : InjOn g N.space := by
    intro x hx y hy he
    exact hfi hx hy (S.injective he)
  have hgp : g p = 0 := by simp only [g, hfp, map_zero]
  have hgint : (0 : C3) ∈ interior (g '' N.space) := by
    have hopen : IsOpen (S '' interior (f '' N.space)) :=
      S.toHomeomorph.isOpenMap _ isOpen_interior
    have hsub : S '' interior (f '' N.space) ⊆ g '' N.space := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      exact ⟨x, hx, rfl⟩
    exact interior_maximal hsub hopen ⟨0, hint, S.map_zero⟩
  have hnormal (x : T.index → ℝ × V3) : (g x).2 = w * (H (T.inverse x)).2 := by
    change w * (f x).2 = w * (H (T.inverse x)).2
    rw [zF]
    change w * ((H (T.inverse x)).2 - (H (T.inverse p)).2) = w * (H (T.inverse x)).2
    rw [hpzero, sub_zero]
  have dAZ (x : T.index → ℝ × V3) : (g x).2 = 0 ↔ (H (T.inverse x)).2 = 0 := by
    rw [hnormal]
    exact mul_eq_zero.trans (or_iff_right hw)
  have fO (x : T.index → ℝ × V3) :
      (g x).1.1 = (H (T.inverse x)).1.1 - (H (T.inverse p)).1.1 := by
    change (f x).1.1 = _
    rw [zF]
    rfl
  by_cases hpF : (T.inverse p : X) ∈ frontier R
  · have kF : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases T.duS (T.aS5 p) with ⟨lU, _⟩ | ⟨kF, _⟩
      · exact False.elim (hpF.2 (lU hpH))
      · exact kF
    have aj9 : ∀ x ∈ H.source,
        x ∈ j '' closedBall (0 : V2) 1 ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
      rcases T.duS (T.aS5 p) with ⟨lU, _⟩ | ⟨_, aj9⟩
      · exact False.elim (hpF.2 (lU hpH))
      · exact aj9
    let ell : C3 →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have cW := H.aN7 ell.toContinuousAffineMap hell kF
    have erZ : (H (T.inverse p)).1.1 = 0 := (cW.apply_mem_iff hpH).mpr hpF
    have a1l (x : T.index → ℝ × V3) : (g x).1.1 = (H (T.inverse x)).1.1 := by
      rw [fO, erZ, sub_zero]
    refine ⟨true, g, hg, hgi, hgp, hgint, hnormal, ?_, ?_, ?_⟩
    · intro x hx
      have h := (T.ejJ (T.e4X p hx)).symm.trans
        (kF _ (hNS hx))
      simpa only [true_implies, a1l] using h
    · intro x hx
      have h := (T.gX5 (T.e4X p hx)).symm.trans
        (aj9 _ (hNS hx))
      simpa only [true_implies, a1l, dAZ] using h
    · intro x hx
      have h := (T.c50 (T.e4X p hx)).symm.trans
        (cW.apply_mem_iff (hNS hx)).symm
      change x ∈ (T.marked 1).space ↔ (H (T.inverse x)).1.1 = 0 at h
      simpa only [true_and, a1l] using h
  · have bYT := T.ab1g p hpF
    have hNR (x : T.index → ℝ × V3) (hx : x ∈ N.space) : (T.inverse x : X) ∈ R :=
      interior_subset (bYT hx)
    have iYr (x : T.index → ℝ × V3) (hx : x ∈ N.space) :
        x ∈ (T.marked 2).space ↔ (H (T.inverse x)).2 = 0 := by
      rw [← T.gX5 (T.e4X p hx)]
      rcases T.duS (T.aS5 p) with ⟨_, hd⟩ | ⟨hr, hd⟩
      · exact hd _ (hNS hx)
      · have hR := (hr _ (hNS hx)).mp (hNR x hx)
        simpa only [hR, true_and] using hd _ (hNS hx)
    refine ⟨false, g, hg, hgi, hgp, hgint, hnormal, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Bool.false_eq_true, false_implies, iff_true]
      exact (T.ejJ (T.e4X p hx)).mp (hNR x hx)
    · intro x hx
      simpa only [Bool.false_eq_true, false_implies, true_and, dAZ] using iYr x hx
    · intro x hx
      simp only [Bool.false_eq_true, false_and, iff_false]
      intro hxB
      exact ((T.c50 (T.e4X p hx)).mpr hxB).2
        (bYT hx)
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V0" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
local notation "pi" => aU8 (Fin 0) (Fin 3) L0
noncomputable def aOP : C(V3 × X0, X0) :=
  ⟨fun z => (z.2.1, z.2.2 + QuotientAddGroup.mk z.1),
    (continuous_snd.fst).prodMk
      (continuous_snd.snd.add (QuotientAddGroup.continuous_mk.comp continuous_fst))⟩
@[simp] theorem d0m (y : X0) :
    aOP (0, y) = y := by
  change (y.1, y.2 + QuotientAddGroup.mk (0 : V3)) = y
  simp
theorem ndk (w : V3)
    (x : Fin 0 → ℝ) (v : V3) :
    aOP (w, (x, QuotientAddGroup.mk v)) =
      (x, QuotientAddGroup.mk (v + w)) := by
  change (x, QuotientAddGroup.mk v + QuotientAddGroup.mk w) = _
  rw [← QuotientAddGroup.mk_add]
theorem c5Y (w : V3) (y : X0) :
    Q0 (aOP (w, y)) =
      (((Q0 y).1.1 + (w 0 : C0), (Q0 y).1.2 + (w 1 : C0)),
        (Q0 y).2 + (w 2 : C0)) := by
  obtain ⟨x, v⟩ := y
  induction v using Quotient.inductionOn with
  | h v =>
    rw [ndk]
    change ((((v 0 + w 0 : ℝ) : C0), ((v 1 + w 1 : ℝ) : C0)),
      ((v 2 + w 2 : ℝ) : C0)) = _
    simp only [AddCircle.coe_add]
    rfl
theorem aex.achR
    {E κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {Y : E → X0} {w : E → V3} {S : Set E}
    (hY : e5 d Y S) (hw : fF w S) :
    e5 d (fun x => aOP (w x, Y x)) S := by
  classical
  let n : V3 →L[ℝ] V0 := ContinuousLinearMap.pi fun j =>
    match j with
    | Sum.inl i => Fin.elim0 i
    | Sum.inr i => ContinuousLinearMap.proj i
  have bWy (u : V3) (v : V0) :
      aOP (u, pi v) = pi (v + n u) := by
    rw [show pi v = ((fun i => v (Sum.inl i)),
      QuotientAddGroup.mk (fun j => v (Sum.inr j))) from rfl,
      ndk]
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · rfl
  refine ⟨aOP.continuous.comp_continuousOn
    (hw.continuousOn.prodMk hY.continuousOn), ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let split := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
    (fun _ => ℝ)).toContinuousAffineEquiv
  let a := a0.trans split.symm
  have ha (z : V3) (hz : z ∈ (d i).target) : pi (a z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let v : E → V0 := a ∘ (d i) ∘ Y
  have hv : fF v J.space := by
    simpa only [v, Function.comp_def, ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      aae.postcomp a.toContinuousAffineMap
  have aAx (y : E) (hy : y ∈ J.space) : pi (v y) = Y y := by
    change pi (a (d i (Y y))) = Y y
    rw [ha _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  have hn : fF (fun y => n (w y)) J.space := by
    exact (hw.restrict J hJ hJS).postcomp n.toContinuousAffineMap
  have hlocal : e5 d
      (fun y => aOP (w y, Y y)) J.space := by
    apply (hd.cxg (hv.add hn)).congr
    intro y hy
    change pi (v y + n (w y)) = aOP (w y, Y y)
    rw [← bWy, aAx y hy]
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨j, N, W, hN, hNJ, hW, hxW, hWN, htarget, oA⟩ :=
    hlocal.coordinates ⟨x, hxJ⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨j, N, V ∩ (Subtype.val : S → E) ⁻¹' O,
    hN, hNJ.trans hJS, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hVJ ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzJ⟩ : J.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWN ⟨⟨z, hzJ⟩, hzW, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem ab10 :
    ∃ b : V2 → (T.index → ℝ × V3), fF b D ∧
      InjOn b D ∧ b '' D = (T.marked 2).space ∧
      (∀ z ∈ D, T.parameter (b z) = z) ∧
      (∀ z ∈ D, (T.inverse (b z) : X) = j z) ∧
      ∀ z ∈ D, b z ∈ (T.marked 1).space ↔ z ∈ Q := by
  classical
  have hu : fF T.parameter (T.marked 2).space :=
    ⟨T.marked 2, T.aDd 2, rfl,
      fun s hs => T.bYV s (T.arG 2 hs)⟩
  obtain ⟨H0, _, m9D⟩ := hu.akI T.i0l.1
  let H : (T.marked 2).space ≃ₜ D :=
    H0.trans (Homeomorph.setCongr T.i0l.2)
  have anh (x : (T.marked 2).space) : (H x : V2) = T.parameter x := m9D x
  have hH : H.f8 := ⟨T.parameter, hu, anh⟩
  obtain ⟨b, hb, hvalue⟩ := hH.symm
  have hmem (z : V2) (hz : z ∈ D) : b z ∈ (T.marked 2).space := by
    rw [← hvalue ⟨z, hz⟩]
    exact (H.symm ⟨z, hz⟩).property
  have u7 (z : V2) (hz : z ∈ D) : T.parameter (b z) = z := by
    rw [← hvalue ⟨z, hz⟩, ← anh (H.symm ⟨z, hz⟩), H.apply_symm_apply]
  refine ⟨b, hb, ?_, ?_, u7, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (u7 x hx).symm.trans ((congrArg T.parameter hxy).trans (u7 y hy))
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hmem z hz
    · intro hx
      refine ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, ?_⟩
      rw [← hvalue (H ⟨x, hx⟩), H.symm_apply_apply]
  · intro z hz
    have hj := (T.i0m (hmem z hz)).2
    rw [u7 z hz] at hj
    exact hj.symm
  · intro z hz
    have lW := T.rqh (hmem z hz)
    rw [u7 z hz, ← T.gX7] at lW
    exact (and_iff_right (hmem z hz)).symm.trans lW.symm
end PoincareMT.aY.aoJ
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
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
theorem uY.ab0r
    (P : uY e R j) (he : j3 e R)
    (fwO : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (F : E → X) (hF : e5 e F (Q ×ˢ I))
    (hFi : InjOn F (Q ×ˢ I)) (cW : MapsTo F (Q ×ˢ I) (frontier R))
    (hcenter : ∀ z ∈ Q, F (z, 0) = j z)
    (duP : IsOpen ((Subtype.val : frontier R → X) ⁻¹'
      (F '' (Q ×ˢ Ioo (-1 : ℝ) 1)))) :
    ∃ (a : ℝ) (q : E → E), 0 < a ∧ a ≤ 1 / 2 ∧
      fF q (Q ×ˢ Icc (-a) a) ∧
      InjOn q (Q ×ˢ Icc (-a) a) ∧
      MapsTo q (Q ×ˢ Icc (-a) a) (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ z ∈ Q, q (z, 0) = (z, 0)) ∧
      (∀ z ∈ Q ×ˢ Icc (-a) a, (q z).2 = 0 ↔ z.2 = 0) ∧
      (∀ z ∈ Q ×ˢ Icc (-a) a, P.map (q z) = F z) ∧
      IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
        (q '' (Q ×ˢ Ioo (-a) a))) := by
  obtain ⟨a, ha, a8q, sW⟩ := P.m5a
    he.closed fwO F hF.continuousOn cW hcenter
  have ha1 : a ≤ 1 := by linarith
  obtain ⟨k, _, hleft, wL, _, hq, hqi, hqm, hqc, ajO⟩ :=
    P.knU he F hF hFi cW hcenter ha ha1 sW
  have kF : D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ D ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have rpY (z : E) (hz : z ∈ Q ×ˢ Icc (-a) a) :
      P.map (k (F z)) = F z := wL (F z) (image_mono kF (sW hz))
  have i0h := Set.InjOn.rpZ (isCompact_sphere (0 : V2) 1)
    hFi hF.continuousOn duP ha1
  exact ⟨a, k ∘ F, ha, a8q, hq, hqi, hqm, hqc, ajO, rpY,
    P.ab0s F k hleft rpY hqm i0h⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V0" => ((Fin 0 ⊕ Fin 3) → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "pi" => aU8 (Fin 0) (Fin 3) L0
theorem aex.kpI
    {E κ : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E]
    {d : κ → Qa X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (theta : ℝ) {Y : E → X0} {S : Set E}
    (hY : e5 d Y S) :
    e5 d (cp6 theta ∘ Y) S := by
  classical
  let m : V0 →L[ℝ] V0 := ContinuousLinearMap.pi fun j =>
    if j = Sum.inr (2 : Fin 3) then 0 else ContinuousLinearMap.proj j
  let b : V0 := fun j => if j = Sum.inr (2 : Fin 3) then theta else 0
  let a : V0 →ᴬ[ℝ] V0 := m.toContinuousAffineMap + ContinuousAffineMap.const ℝ V0 b
  have eLm (v : V0) : cp6 theta (pi v) = pi (a v) := by
    change cp6 theta
      ((fun i => v (Sum.inl i)), QuotientAddGroup.mk (fun j => v (Sum.inr j))) = _
    rw [ab0S]
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply congrArg QuotientAddGroup.mk
      funext j
      fin_cases j <;> simp [a, b, m]
  refine ⟨(cp6 theta).continuous.comp_continuousOn
    hY.continuousOn, ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hYi, aae⟩ := hY.coordinates x
  obtain ⟨a0, ha0⟩ := hd.cMT i
  let split := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 0) (Fin 3)
    (fun _ => ℝ)).toContinuousAffineEquiv
  let lift := a0.trans split.symm
  have hlift (z : V3) (hz : z ∈ (d i).target) : pi (lift z) = (d i).symm z := by
    rw [ha0 z hz]
    rfl
  let v : E → V0 := lift ∘ (d i) ∘ Y
  have hv : fF v J.space := by
    simpa only [v, Function.comp_def, ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      aae.postcomp lift.toContinuousAffineMap
  have aAx (y : E) (hy : y ∈ J.space) : pi (v y) = Y y := by
    change pi (lift (d i (Y y))) = Y y
    rw [hlift _ ((d i).map_source (hYi hy)), (d i).left_inv (hYi hy)]
  have hlocal : e5 d
      (cp6 theta ∘ Y) J.space := by
    apply (hd.cxg (hv.postcomp a)).congr
    intro y hy
    change pi (a (v y)) = cp6 theta (Y y)
    rw [← eLm, aAx y hy]
  have hxJ : (x : E) ∈ J.space := hVJ ⟨x, hxV, rfl⟩
  obtain ⟨j, N, W, hN, hNJ, hW, hxW, hWN, htarget, oA⟩ :=
    hlocal.coordinates ⟨x, hxJ⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have xQ : (x : E) ∈ O := by
    change (⟨x, hxJ⟩ : J.space) ∈ Subtype.val ⁻¹' O
    rw [hOW]
    exact hxW
  refine ⟨j, N, V ∩ (Subtype.val : S → E) ⁻¹' O,
    hN, hNJ.trans hJS, hV.inter (hO.preimage continuous_subtype_val),
    ⟨hxV, xQ⟩, ?_, htarget, oA⟩
  rintro y ⟨z, hz, rfl⟩
  have hzJ : (z : E) ∈ J.space := hVJ ⟨z, hz.1, rfl⟩
  have hzW : (⟨z, hzJ⟩ : J.space) ∈ W := by
    rw [← hOW]
    exact hz.2
  exact hWN ⟨⟨z, hzJ⟩, hzW, rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "L" => afI (Fin 1)
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "H" => abh (Fin 2) (Fin 1) L
local notation "B" => agD (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
theorem ab0B
    {α β : Type*}
    {e : α → Qa X (Fin 3 → ℝ)}
    {d : β → Qa X (Fin 3 → ℝ)}
    (hd : aex (Fin 2) (Fin 1) L d)
    (he : j3 e R)
    (r : C(cp5, H)) (hr : Function.Surjective r)
    (abD : ∀ a b : cp5,
      r a = r b ↔ a.1 = b.1 ∧ ((a.2 : ℝ) = b.2 ∨
        ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = p) ∨
        ((a.2 : ℝ) = p ∧ (b.2 : ℝ) = 0)))
    (fq : ∀ a : cp5, ‖(a.1 : V2)‖ = 1 →
      r a = dKd a)
    (u : E → X) (hu : e5 e u (D ×ˢ Icc 0 p))
    (dZw : ∀ a : cp5,
      u ((a.1 : V2), (a.2 : ℝ)) =
        ((aoO (Fin 2) (Fin 1) L).symm (r a) : X))
    (phi : C(H, H)) (F : (ContinuousMap.id H).HomotopyRel phi B) :
    ∃ g : H ≃ₜ H,
      bbz e d (bjS (Fin 2) (Fin 1) L g) ∧
      Nonempty (phi.HomotopyRel ⟨g, g.continuous⟩ B) ∧
      Nonempty ((ContinuousMap.id H).HomotopyRel ⟨g, g.continuous⟩ B) := by
  obtain ⟨h, hh, hhB⟩ := ab0C r hr abD fq
  let Q := aoO (Fin 2) (Fin 1) L
  let hR := bjS (Fin 2) (Fin 1) L h
  have cpG : e5 e
      (fun z => (hR (bHj z) : X)) (D ×ˢ Icc 0 p) :=
    hu.congr (by
      intro z hz
      let a : cp5 := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
      have hq : Q (bHj z) = dKd a :=
        gda a.1 a.2
      have hvalue : hR (bHj z) = Q.symm (r a) := by
        change Q.symm (h (Q (bHj z))) = Q.symm (r a)
        rw [hq, hh a]
      exact (dZw a).trans (congrArg Subtype.val hvalue).symm)
  have hPL : aa8 d e ⟨hR, hR.continuous⟩ :=
    hd.ab0u he ⟨hR, hR.continuous⟩ cpG
  have ab0D : bbz e d
      (bjS (Fin 2) (Fin 1) L h.symm) := by
    change bbz e d hR.symm
    exact hPL.m8F.m8G
  have hB (x : H) (hx : x ∈ B) : h.symm x = x := by
    have hval := congrArg h.symm (hhB x hx)
    rw [h.symm_apply_apply] at hval
    exact hval.symm
  obtain ⟨jw, hid⟩ := ab0E
    phi ⟨h.symm, h.symm.continuous⟩ F hB
  exact ⟨h.symm, ab0D, jw, hid⟩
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
local notation "Q0" => afz.trans ahg
theorem ab6S
    {E : Type*} [Qb E] {K : Set E}
    (hK : Qe K) (hne : K.Nonempty)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g) : Function.Surjective g := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hrange : (range g).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
  exact range_eq_univ.mp (IsClopen.eq_univ
    ⟨(isCompact_range g.continuous).isClosed, hg.isOpenMap.isOpen_range⟩ hrange)
theorem nbh
    {E : Type*} [Qb E] {K : Set E}
    (hK : Qe K) (hne : K.Nonempty) (phi : C(H0, H0))
    (c : E × ℝ → X0) {R : Set X0}
    (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (g : C(K, C0 × C0)) (hg : IsCoveringMap g)
    (zW : ∀ x : K, (Q0 (q5 phi (c (x, 0)))).1 = g x) :
    ∀ theta : C0,
      (frontier R ∩ wM phi ⁻¹' {theta}).Nonempty := by
  intro theta
  obtain ⟨x, hx⟩ := ab6S hK hne g hg (0, theta)
  refine ⟨c (x, 0), hzero.subset ⟨(x, 0), ⟨x.property, rfl⟩, rfl⟩, ?_⟩
  change wM phi (c (x, 0)) = theta
  rw [bnI, zW, hx]
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
noncomputable def bnJ
    (phi : C(H0, H0)) (R : Set X0) (theta : C0) :
    C((R ∩ wM phi ⁻¹' {theta} : Set X0), C0) :=
  ⟨fun x => (ahg (phi (afz x))).1.1,
    (ahg.continuous.comp
      (phi.continuous.comp (afz.continuous.comp continuous_subtype_val))).fst.fst⟩
theorem i1h
    (phi : C(H0, H0)) (R : Set X0) (theta : C0)
    (x : ↥(R ∩ wM phi ⁻¹' {theta})) :
    bnJ phi R theta x = (Q0 (q5 phi x)).1.1 := by
  change _ = (ahg (afz
    (afz.symm (phi (afz x))))).1.1
  rw [afz.apply_symm_apply]
  rfl
theorem rsZ
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {c alpha beta : ℝ}
    (ha : c < alpha) (hab : alpha ≤ beta) (hb : beta < c + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (theta : C0) (x : ↥(R ∩ wM phi ⁻¹' {theta}))
    (hinj : Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C((R ∩ wM phi ⁻¹' {theta} : Set X0), X0)) x)) :
    Function.Injective (FundamentalGroup.map (bnJ phi R theta) x) := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let S := R ∩ wM phi ⁻¹' {theta}
  let inc : C(S, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let ambient : C(X0, H0) := afz
  let coords : C(H0, (C0 × C0) × C0) := ahg
  let f := coords.comp (phi.comp (ambient.comp inc))
  have hf : Function.Injective (FundamentalGroup.map f x) := by
    change Function.Injective (FundamentalGroup.map (coords.comp (phi.comp (ambient.comp inc))) x)
    rw [FundamentalGroup.map_comp, FundamentalGroup.map_comp, FundamentalGroup.map_comp]
    exact (ahg.bjn
      (phi (ambient (inc x)))).injective.comp
      ((F.eji (ambient (inc x))).1.comp
        ((afz.bjn (inc x)).injective.comp hinj))
  obtain ⟨H, _⟩ := AddCircle.kpR p ha hb
    (show alpha ∈ Icc alpha beta from ⟨le_rfl, hab⟩) f (fun y => hR y.property.1)
  let bwC : C(C0, (C0 × C0) × C0) :=
    ⟨fun z => ((z, theta), (alpha : C0)),
      (continuous_id.prodMk continuous_const).prodMk continuous_const⟩
  have xg : bwC.comp (bnJ phi R theta) =
      ⟨fun y => ((f y).1, (alpha : C0)), f.continuous.fst.prodMk continuous_const⟩ := by
    apply ContinuousMap.ext
    intro y
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact y.property.2.symm
    · rfl
  have hg := FundamentalGroup.rqY H.toHomotopy x hf
  rw [← xg, FundamentalGroup.map_comp] at hg
  exact Function.Injective.of_comp hg
theorem ab6X
    (phi : C(H0, H0)) (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {R : Set X0} {c alpha beta : ℝ}
    (ha : c < alpha) (hab : alpha ≤ beta) (hb : beta < c + p)
    (hR : R ⊆ rG phi ⁻¹' AddCircle.nV p alpha beta)
    (theta : C0)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    (ab68 : ∀ x : ↥(R ∩ wM phi ⁻¹' {theta}),
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion
        (inter_subset_left : R ∩ wM phi ⁻¹' {theta} ⊆ R)) x)) :
    ∀ x, Function.Injective (FundamentalGroup.map (bnJ phi R theta) x) := by
  intro x
  apply rsZ phi F ha hab hb hR theta x
  let inclusion : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
  let i1g := ContinuousMap.inclusion
    (inter_subset_left : R ∩ wM phi ⁻¹' {theta} ⊆ R)
  change Function.Injective (FundamentalGroup.map (inclusion.comp i1g) x)
  rw [FundamentalGroup.map_comp]
  exact (a2j (i1g x)).comp (ab68 x)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
theorem ab6U {ι κ : Type*}
    (e : ι → Qa X0 V3)
    (d : κ → Qa X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (phi : C(H0, H0))
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {R : Set X0} (he : j3 e R) (x : X0) (hx : x ∈ frontier R) :
    ∃ (G : Qa X0 V3) (psi : V3 →ᴬ[ℝ] ℝ) (u : V3)
      (K : SimplicialComplex ℝ V3) (w : V3 → ℝ),
      psi.contLinear u = 1 ∧ x ∈ G.source ∧ psi (G x) = 0 ∧
      G x ∈ interior K.space ∧ K.faces.Finite ∧ K.space ⊆ G.target ∧
      K.n9 w ∧ K.aTV psi.toAffineMap ∧
      (∀ i, (e i).symm.trans G ∈ jz V3) ∧
      (∀ y ∈ G.source, y ∈ R ↔ 0 ≤ psi (G y)) ∧
      ∀ y ∈ G.source, G y ∈ K.space →
        wM phi y = (w (G y) : C0) := by
  classical
  obtain ⟨psi, u, G, hu, hxG, amE, hG, hGR⟩ := he.halfspace x hx
  obtain ⟨K, w, hK, hxK, hKt, hw, hlift⟩ :=
    rsV e d hd phi jw x G hG hxG
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset V3) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨J, hJ, hJK, _, iZv⟩ :=
    K.bNi hK hn {psi.toAffineMap}
  refine ⟨G, psi, u, J, w, hu, hxG, amE, ?_, hJ, ?_,
    hJK.a50 hw, iZv psi.toAffineMap (Finset.mem_singleton_self _), hG, hGR, ?_⟩
  · simpa only [hJK.aaN] using hxK
  · rw [hJK.aaN]; exact hKt
  · intro y hyG hyJ
    exact hlift y hyG (hJK.aaN.subset hyJ)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.acr
local notation "V3" => (Fin 3 → ℝ)
theorem m7I
    {X α : Type*} [Qb X] {R : Set X}
    (e : α → Qa X V3)
    (p : ℝ) [Fact (0 < p)] (q : C(R, AddCircle p))
    (G : Qa X V3)
    (hG : ∀ i, (e i).symm.trans G ∈ jz V3)
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (w : V3 → ℝ) (hw : K.n9 w)
    (hlift : ∀ (y : R), (y : X) ∈ G.source → G y ∈ K.space →
      q y = (w (G y) : AddCircle p))
    (x : R) (hxG : (x : X) ∈ G.source) (hxK : G x ∈ interior K.space)
    (hreg : ∀ z ∈ K.vertices, w z ≠ w (G x)) :
    ∃ (a : ℝ) (ell : V3 →ᴬ[ℝ] ℝ) (v : V3)
      (T : Qa X V3),
      (a : AddCircle p) = q x ∧ ell.contLinear v = 1 ∧
      (x : X) ∈ T.source ∧ ell (T x) = 0 ∧
      (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      (∀ (y : R), (y : X) ∈ T.source →
        q y = ((ell (T y) + a : ℝ) : AddCircle p)) ∧
      ∀ (y : R), (y : X) ∈ T.source → (q y = q x ↔ ell (T y) = 0) := by
  obtain ⟨ell, v, Q, b5D, hxQ, _, hQs, _, akn, ju⟩ :=
    K.m7K hK hw hxK hreg
  let a := w (G x)
  let W := ell ⁻¹' Ioo (a - p / 2) (a + p / 2)
  have hW : IsOpen W := isOpen_Ioo.preimage ell.continuous
  let I := OpenPartialHomeomorph.ofSet W hW
  let T := (G.trans Q).trans I
  let a0C := ell - ContinuousAffineMap.const ℝ V3 a
  have hp : 0 < p := Fact.out
  have hax : (a : AddCircle p) = q x := (hlift x hxG (interior_subset hxK)).symm
  have hxT : (x : X) ∈ T.source := by
    refine ⟨⟨hxG, hxQ⟩, ?_⟩
    change ell (Q (G x)) ∈ Ioo (a - p / 2) (a + p / 2)
    rw [ju _ hxQ]
    change a - p / 2 < a ∧ a < a + p / 2
    constructor <;> linarith
  have hI : I ∈ jz V3 :=
    ⟨adV (ContinuousAffineMap.id ℝ V3) hW,
      adV (ContinuousAffineMap.id ℝ V3) hW⟩
  have zW (y : R) (hy : (y : X) ∈ T.source) :
      q y = (ell (T y) : AddCircle p) := by
    change q y = (ell (Q (G y)) : AddCircle p)
    rw [ju (G y) hy.1.2]
    exact hlift y hy.1.1 (interior_subset (hQs hy.1.2))
  refine ⟨a, a0C, v, T, hax, ?_, hxT, ?_, ?_, ?_, ?_⟩
  · simpa only [a0C, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using b5D
  · change ell (Q (G x)) - a = 0
    rw [ju _ hxQ]; exact sub_self a
  · intro i
    simpa only [T, OpenPartialHomeomorph.trans_assoc] using
      (jz V3).trans
        ((jz V3).trans (hG i) akn) hI
  · intro y hy
    change q y = ((ell (T y) - a + a : ℝ) : AddCircle p)
    simpa only [sub_add_cancel] using zW y hy
  · intro y hy
    have hyW : ell (T y) ∈ Ioo (a - p / 2) (a + p / 2) := hy.2
    have hyI : ell (T y) ∈ Ico (a - p / 2) (a - p / 2 + p) :=
      ⟨hyW.1.le, by linarith [hyW.2]⟩
    have haI : a ∈ Ico (a - p / 2) (a - p / 2 + p) := by
      constructor <;> linarith
    rw [zW y hy, ← hax, AddCircle.coe_eq_coe_iff_of_mem_Ico hyI haI]
    change ell (T y) = a ↔ ell (T y) - a = 0
    exact sub_eq_zero.symm
end PoincareMT.aY.acr
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
noncomputable def b78 (P : uY e R j)
    (a p : ℝ) (u : E → X) (z : E) : X :=
  if z.2 ≤ a / 2 then P.map (cMZ a z) else
    if p - a / 2 ≤ z.2 then P.map (cM0 a p z) else u z
theorem d0g (P : uY e R j)
    (a p : ℝ) (u : E → X) {z : E} (hz : z.2 ≤ a / 2) :
    P.b78 a p u z = P.map (cMZ a z) := by
  simp only [b78, if_pos hz]
theorem d0h (P : uY e R j)
    {a p : ℝ} (o8 : a / 2 < p - a / 2) (u : E → X)
    {z : E} (hz : p - a / 2 ≤ z.2) :
    P.b78 a p u z = P.map (cM0 a p z) := by
  have hn : ¬ z.2 ≤ a / 2 := by linarith
  simp only [b78, if_neg hn, if_pos hz]
theorem dJ5 (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2) (u : E → X)
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    {z : E} (hz : z ∈ D ×ˢ Icc (a / 2) (p - a / 2)) :
    P.b78 a p u z = u z := by
  have hfrac : (a / 2) / a = (1 / 2 : ℝ) := by
    rw [div_right_comm, div_self ha.ne']
  by_cases hlo : z.2 ≤ a / 2
  · have heq : z = (z.1, a / 2) := Prod.ext rfl (le_antisymm hlo hz.2.1)
    rw [P.d0g a p u hlo, dJ3, heq]
    change P.map (z.1, (a / 2) / a) = u (z.1, a / 2)
    rw [hfrac]
    exact (jG z.1 hz.1).symm
  · by_cases hup : p - a / 2 ≤ z.2
    · have heq : z = (z.1, p - a / 2) := Prod.ext rfl (le_antisymm hz.2.2 hup)
      rw [P.d0h o8 u hup, dJ4, heq]
      have htime : (p - a / 2 - p) / a = -(1 / 2 : ℝ) := by
        rw [show p - a / 2 - p = -(a / 2) by ring, neg_div, hfrac]
      change P.map (z.1, (p - a / 2 - p) / a) = u (z.1, p - a / 2)
      rw [htime]
      exact (j4 z.1 hz.1).symm
    · simp only [b78, if_neg hlo, if_neg hup]
theorem iZK (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (u : E → X) (z : V2) (hz : z ∈ D) :
    P.b78 a p u (z, 0) = j z ∧ P.b78 a p u (z, p) = j z := by
  constructor
  · rw [P.d0g a p u (by dsimp; linarith), dJ3]
    simpa only [zero_div] using P.central z hz
  · rw [P.d0h o8 u (by dsimp; linarith), dJ4]
    simpa only [sub_self, zero_div] using P.central z hz
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem rt5
    {s t : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 3) (ht : t ∈ T.ambient.faces) (htcard : t.card = 4)
    (hst : s ⊆ t) :
    ∃ v, v ∉ s ∧ insert v s = t ∧ v ∉ (T.marked 2).space := by
  classical
  obtain ⟨v, hvs, hvt⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hst, (show s.card + 1 = t.card by omega)⟩
  refine ⟨v, hvs, hvt, ?_⟩
  intro hvD
  have hvt' : v ∈ t := hvt ▸ Finset.mem_insert_self v s
  have hvK := T.ambient.ala ht hvt'
  have hv : v ∈ (T.marked 2).vertices :=
    (SimplicialComplex.fux (T.arG 2) hvK).mp hvD
  have htD : t ∈ (T.marked 2).faces := by
    apply T.cWv 2 t ht
    intro z hz
    rw [← hvt] at hz
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact hv
    · exact (T.marked 2).ala hs hzs
  have hbound := T.cE2 htD
  omega
end PoincareMT.aY.aoJ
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
theorem acBB {ι κ : Type*}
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
        ∀ U : Set X0, IsOpen U → S ⊆ U →
          ∃ (s : Finset R) (L : SimplicialComplex ℝ (s → ℝ × V3))
            (HB : L.space ≃ₜ frontier R) (C : (s → ℝ × V3) × ℝ → X0),
            L.faces.Finite ∧
            e5 e C (L.space ×ˢ Icc (-1 : ℝ) 1) ∧
            Topology.IsEmbedding
              (fun z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)) => C z) ∧
            (∀ x : L.space, C ((x : s → ℝ × V3), 0) = HB x) ∧
            (∀ z : (L.space ×ˢ Icc (-1 : ℝ) 1 : Set ((s → ℝ × V3) × ℝ)),
              (C z ∈ frontier R ↔ (z : (s → ℝ × V3) × ℝ).2 = 0) ∧
              (C z ∈ R ↔ 0 ≤ (z : (s → ℝ × V3) × ℝ).2) ∧
              (C z ∈ (interior R)ᶜ ↔ (z : (s → ℝ × V3) × ℝ).2 ≤ 0)) ∧
            ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
              MapsTo C (L.space ×ˢ Icc (-delta) delta) U ∧
              ∀ eps : ℝ, 0 < eps → eps ≤ delta →
                IsOpen (C '' (L.space ×ˢ Ioo (-eps) eps)) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space X0 :=
    (afz.trans ahg).isEmbedding.t2Space
  obtain ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw⟩ := m9Z e d hd phi jw F a b ha hab hb he0 boM
  refine ⟨hSa, hna, hSb, hnb,
    hdisjoint, hR, he, cW, aec, bNG, bTn,
    hne, bzw, ?_⟩
  intro U hU hSU
  exact he.rwf hR aec hne bzw hU
    (cW.subset.trans hSU)
end PoincareMT.aY.cdw
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU.bbC
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {j : P2 → t.Carrier}
  {R wS : Set M} {a b : wZ.m9 8 1}
  {W : Set s.Carrier} {ε : ℝ}
  (N : bbC step j R wS a b W ε)
theorem nf6 {v : V3} (hv : v ∈ N.arP.space)
    (hvJ : v ∈ interior N.support.space) (alA : 0 < (N.coordinates v).1.1) :
    N.parameter v ∈ interior (N.parameter '' N.arP.space) := by
  have hvS := N.bKl.subset hv
  have hnot : N.parameter v ∉ _root_.frontier (wZ.m9 8 1) := by
    intro h
    have hB := (N.fuO v hvS).mpr
      ((PoincareMT.aY.dO.Annuli.bzm _).mp h)
    exact alA.ne' (N.ksH.subset hB).2
  have hint : N.parameter v ∈ interior (wZ.m9 8 1) := by
    by_contra h
    exact hnot ⟨subset_closure (N.i2L hvS), h⟩
  rw [N.bKl]
  exact N.fv3 v hvS hvJ hint
end Geometry.aaU.bbC
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem acx8 : Ann ⊆ closure (interior Ann) := by
  intro x hx
  by_cases hi : x ∈ interior Ann
  · exact subset_closure hi
  have hf : x ∈ frontier Ann := ⟨subset_closure hx, hi⟩
  obtain ⟨H, B, hxH, _, hB, _, _, kF, _⟩ :=
    PoincareMT.aY.dO.rBH hx
      ((bzm x).mp hf)
  let ell : P2 →ᴬ[ℝ] ℝ := B.toContinuousLinearMap.toContinuousAffineMap
  have hopen : IsOpenMap (ell : P2 → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hB))
  have hreg : closure (interior ((ell : P2 → ℝ) ⁻¹' Ici 0)) =
      (ell : P2 → ℝ) ⁻¹' Ici 0 := by
    rw [← hopen.preimage_interior_eq_interior_preimage ell.continuous, interior_Ici,
      ← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have himage : H.IsImage Ann ((ell : P2 → ℝ) ⁻¹' Ici 0) :=
    fun {y} hy => (kF y hy).symm
  have hh := himage.interior.closure.apply_mem_iff hxH
  rw [hreg] at hh
  exact hh.mp ((himage.apply_mem_iff hxH).mpr hx)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qa M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier} {R wS : Set M}
namespace aLz
variable (D : aLz step K₀ A₀ j R wS)
def endpoint : V → t.Carrier := (D.states D.length).map
def projected : V → s.Carrier := (step.projection ∘ step.inclusion) ∘ D.endpoint
def eic (i : Fin D.length) (a b : Finset V3) : AffineSubspace ℝ V3 :=
  affineSpan ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3)) ⊓ affineSpan ℝ (b : Set V3)
def iTX (i : Fin D.length) (a b : Finset V3) : Set V3 :=
  {z | z ∈ D.eic i a b ∧
    Module.finrank ℝ (D.eic i a b).direction = 0}
def cw7 : Set s.Carrier :=
  ⋃ i : Fin D.length, ⋃ old : (D.previous i.val).faces,
    ⋃ a ∈ (D.motions i).aJV.faces,
      ⋃ b ∈ ((D.motions i).targets old).faces,
        (D.bYW i).symm '' D.iTX i a b
omit [FiniteDimensional ℝ V] in
theorem mWe (i : Fin D.length) (a b : Finset V3) :
    (D.iTX i a b).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  have hxy := (D.eic i a b).vsub_mem_direction hx.1 hy.1
  rw [Submodule.finrank_eq_zero.mp hx.2, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hxy
  exact hxy
omit [FiniteDimensional ℝ V] in
theorem mWc : D.cw7.Finite := by
  apply Set.finite_iUnion
  intro i
  let : Fintype (D.previous i.val).faces :=
    (D.a9B.subset (D.eCL i.val).1).fintype
  apply Set.finite_iUnion
  intro old
  exact ((D.motions i).duy.subset (D.motions i).cw6).biUnion
    fun a _ => ((D.motions i).cMA old).biUnion
      fun b _ => (D.mWe i a b).image _
omit [FiniteDimensional ℝ V] in
theorem mWN (i : Fin D.length) :
    EqOn D.endpoint ((D.motions i).ambient 1 ∘ (D.states i.val).map)
      (D.previous (i.val + 1)).space := by
  intro x hx
  exact (D.stable (i.val + 1) D.length (by omega) le_rfl hx).trans
    (congrFun (D.transitions i) x)
omit [FiniteDimensional ℝ V] in
theorem acxE (i : Fin D.length) {x : V}
    (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ ((D.order i).val : Set V))) :
    x ∉ (D.previous i.val).space := by
  intro hp
  obtain ⟨a, ha, hxa⟩ := (D.previous i.val).mem_space_iff.mp hp
  obtain ⟨k, hki, hka⟩ := (D.eCL i.val).2.subset ha
  have hsub := D.K.aIr (D.order i).property
    ((D.eCL i.val).1 ha) hx hxa
  rw [← hka] at hsub
  by_cases heq : (D.order i).val = (D.order k).val
  · have hik := D.khn.injective (Subtype.ext heq)
    subst k
    omega
  · have hik := D.kho k i (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
    omega
theorem kj9
    {x y : V} (hx : x ∈ D.K.space) (hy : y ∈ D.K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) (hex : D.projected x ∉ D.cw7) :
    ∃ (i : Fin D.length) (x' y' : V) (old : (D.previous i.val).faces) (a b : Finset V3),
      ((x' = x ∧ y' = y) ∨ (x' = y ∧ y' = x)) ∧
      x' ∈ intrinsicInterior ℝ (convexHull ℝ ((D.order i).val : Set V)) ∧
      x' ∉ (D.previous i.val).space ∧
      y' ∈ intrinsicInterior ℝ (convexHull ℝ (old.val : Set V)) ∧
      a ∈ (D.motions i).aJV.faces ∧ a ∉ (D.motions i).aH3.faces ∧
      b ∈ ((D.motions i).targets old).faces ∧ a.card = 3 ∧ b.card = 3 ∧
      (D.order i).val.card = 3 ∧ old.val.card = 3 ∧ D.boundary i = false ∧
      D.b3o i (D.endpoint x') ∈ intrinsicInterior ℝ
        (convexHull ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3))) ∧
      D.bYW i (D.projected y') ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      affineSpan ℝ ((D.motions i).coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = ⊤ := by
  have hcell : ∀ a : D.K.faces, InjOn D.projected (convexHull ℝ (a.val : Set V)) := by
    simpa only [projected, endpoint, ← D.dYI] using D.khq
  obtain ⟨i, k, x', y', old, a, b, hki, hswap, aGG, bzl, hold, _,
    ha, ha0, hb, hxa, hyb, hac, hbc, hspan, hrank⟩ :=
    step.acxA D.a9B D.order D.khn
      D.kho D.previous D.eCL D.gTG D.boundary
      D.b3o D.bYW D.carrier D.fuQ D.f8m D.gTJ
      D.window D.bwm D.states D.motions D.transitions D.stable hcell hx hy hne hxy
  have hpair : D.projected x' = D.projected y' := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hxy.symm
  have hbase : D.projected x' = D.projected x := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hxy.symm
  have hxQ : D.endpoint x' ∈ (D.b3o i).source :=
    D.bwm i ((D.states D.length).retained (D.order i) (intrinsicInterior_subset aGG))
  have hxB := D.gTJ i hxQ
  have hzero : Module.finrank ℝ (D.eic i a b).direction ≠ 0 := by
    intro hzero
    apply hex
    refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨old,
      mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨b, hb, ?_⟩⟩⟩⟩
    refine ⟨D.b3o i (D.endpoint x'), ⟨?_, hzero⟩, ?_⟩
    · refine ⟨convexHull_subset_affineSpan _ (intrinsicInterior_subset hxa), ?_⟩
      rw [D.f8m]
      change D.bYW i (D.projected x') ∈ affineSpan ℝ (b : Set V3)
      rw [hpair]
      exact convexHull_subset_affineSpan _ (intrinsicInterior_subset hyb)
    · rw [D.f8m]
      exact ((D.bYW i).left_inv hxB).trans hbase
  have hmarked : D.boundary i = true →
      (D.order i).val ∈ D.A.faces ∧ (D.order k).val ∈ D.A.faces := by
    intro hi
    have hiA := (D.gTH i).mp hi
    exact ⟨hiA, D.mPt i k hki hiA⟩
  have hbounds := (D.motions i).mPD D.fyN
    D.A D.nfT (D.order i).property (D.order k).property
    hmarked hac hbc hrank
  have zW : D.boundary i = false := by
    cases hi : D.boundary i with
    | false => rfl
    | true => exact (hzero (hbounds.2.2.2.1 hi)).elim
  have hdim : Module.finrank ℝ (D.motions i).plane.direction = 3 := by
    simpa only [zW, Bool.false_eq_true, ↓reduceIte] using (D.motions i).nf0
  rw [hdim] at hrank
  have ha3 := hac.trans (D.fyN _ (D.order i).property)
  have hb3 := hbc.trans (D.fyN _ (D.order k).property)
  change Module.finrank ℝ (D.eic i a b).direction + 3 =
    (a.card - 1) + (b.card - 1) at hrank
  have haa : a.card = 3 := by omega
  have hbb : b.card = 3 := by omega
  have dgV : (D.order i).val.card = 3 := by
    have hh := D.fyN _ (D.order i).property
    omega
  have e3d : old.val.card = 3 := by
    rw [hold]
    have hh := D.fyN _ (D.order k).property
    omega
  refine ⟨i, x', y', old, a, b, hswap, aGG, D.acxE i aGG,
    ?_, ha, ha0, hb, haa, hbb, dgV, e3d, zW, hxa, hyb, ?_⟩
  · rwa [hold]
  · exact hspan.trans ((D.motions i).gVV zW)
end aLz
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
omit [FiniteDimensional ℝ V] in
theorem aLz.iQW
    {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
    {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    (data : aLz step K₀ A₀ j R wS)
    {E : Set (V × V)} (hE : E.Finite) (acxa : E ⊆ data.relation.space) :
  let B := (fun z : V × V ↦
    step.projection (step.inclusion (data.initial.map z.1))) '' E
  ∃ (n : ℕ) (q : Fin n ≃ B)
    (w : Fin n → a3z (step.projection ∘ step.inclusion))
    (W : Fin n → Set s.Carrier),
    (∀ k, IsOpen (W k) ∧ (q k : s.Carrier) ∈ W k ∧
      IsCompact (closure (W k)) ∧ closure (W k) ⊆ (w k).target ∧
      B ∩ closure (W k) = {(q k : s.Carrier)} ∧
      ∃ a b : data.K.space, a ≠ b ∧ ((a : V), (b : V)) ∈ E ∧
        data.initial.map a ∈ (w k).left.source ∧ data.initial.map b ∈ (w k).right.source ∧
        step.projection (step.inclusion (data.initial.map a)) = (q k : s.Carrier)) ∧
    Pairwise (fun k l ↦ Disjoint (closure (W k)) (closure (W l))) ∧
    Pairwise (fun k l ↦
      Disjoint ((step.projection ∘ step.inclusion) ⁻¹' closure (W k))
        ((step.projection ∘ step.inclusion) ⁻¹' closure (W l))) ∧
    ∀ k a b,
      (t.charts a).symm.trans ((w k).left.trans (s.charts b)) ∈
        jz V3 ∧
      (t.charts a).symm.trans ((w k).right.trans (s.charts b)) ∈
        jz V3 := by
  classical
  let initial := data.initial
  have hZ := data.e2e
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let B := (fun z : V × V ↦ lower z.1) '' E
  have hB : B.Finite := hE.image _
  have z4 (x : B) : ∃ (a b : data.K.space) (w : a3z p),
      a ≠ b ∧ ((a : V), (b : V)) ∈ E ∧
      initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
      lower a = (x : s.Carrier) := by
    obtain ⟨z, hzE, hzx⟩ := x.property
    have hz := hZ.subset (acxa hzE)
    let a : data.K.space := ⟨z.1, data.ayU.symm.subset hz.1⟩
    let b : data.K.space := ⟨z.2, data.ayU.symm.subset hz.2.1⟩
    have hab : a ≠ b := fun heq ↦ hz.2.2.2 (congrArg Subtype.val heq)
    have mPV : initial.map a ≠ initial.map b := fun heq ↦
      hab (initial.embedding.injective heq)
    obtain ⟨w, ha, hb⟩ := step.dt3.eCO
      (fun y ↦ (step.cc7 y).1)
      (fun y ↦ (step.cc7 y).2) hz.2.2.1 mPV
    exact ⟨a, b, w, hab, hzE, ha, hb, hzx⟩
  choose a b w hab hpair ha hb hvalue using z4
  have hxW (x : B) : (x : s.Carrier) ∈ (w x).target := by
    rw [← hvalue x, ← (w x).dIL]
    change p (initial.map (a x)) ∈ (w x).left.target
    exact (congrFun (w x).aU2 _) ▸ (w x).left.map_source (ha x)
  obtain ⟨n, q, W, hV, hdis⟩ := mPW hB
    (fun x ↦ (w x).target) (fun x ↦ (w x).open_target) hxW
  refine ⟨n, q, w ∘ q, W,
    ?_, hdis, mPX p W hdis, ?_⟩
  · intro k
    exact ⟨(hV k).1, (hV k).2.1, (hV k).2.2.1, (hV k).2.2.2.1,
      (hV k).2.2.2.2, a (q k), b (q k), hab _, hpair _, ha _, hb _, hvalue _⟩
  · intro k a b
    exact ⟨step.e2l (w (q k)).left
      (fun x _ ↦ congrFun (w (q k)).aU2 x) a b,
      step.e2l (w (q k)).right
      (fun x _ ↦ congrFun (w (q k)).arF x) a b⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace Geometry.aaU
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
variable {U M ι : Type*} [Qc U] [Qd ℝ U]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxk
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS))
    {j : P2 → t.Carrier} (hj : e5 t.charts j Ann)
    (hji : IsEmbedding (fun x : Ann => j x))
    (hjR : MapsTo j Ann (t.projection ⁻¹' R))
    (kZ : ∀ x : Ann, j x ∈ frontier (t.projection ⁻¹' R) ↔
      depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1)
    (hjF : ∀ x : Ann, (depth 8 (x : P2) = -1 ∨ depth 8 (x : P2) = 1) →
      t.projection (j x) ∈ wS) :
    ∃ K A : SimplicialComplex ℝ P2,
      K.space = Ann ∧ A.space = {x | depth 8 x = -1 ∨ depth 8 x = 1} ∧
      Nonempty (aLz step K A j R wS) := by
  obtain ⟨K, A, hK, hA, hKs, hAs, hAK, hKd, hAd⟩ :=
    PoincareMT.aY.dO.acxe
  have hjK : e5 t.charts j K.space := by rwa [hKs]
  have hjiK : IsEmbedding (fun x : K.space => j x) :=
    hji.comp (Homeomorph.setCongr hKs).isEmbedding
  have hjKR : MapsTo j K.space (t.projection ⁻¹' R) := fun x hx => hjR (hKs.subset hx)
  have iOA (x : K.space) :
      j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : P2) ∈ A.space := by
    rw [hAs]
    exact kZ ⟨x, hKs.subset x.property⟩
  have hjAF (x : A.space) : t.projection (j x) ∈ wS :=
    hjF ⟨x, hKs.subset (hAK x.property)⟩ (hAs.subset x.property)
  exact ⟨K, A, hKs, hAs,
    step.acw6 K A hK hA hKd hAd hAK
      he hF hopen hjK hjiK hjKR iOA hjAF⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qc U] [Qd ℝ U]
  [Qc V] [Qd ℝ V]
  [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem aLz.nfY
    {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
    {K₀ A₀ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    (data : aLz step K₀ A₀ j R wS) :
    ∃ G : I → t.Carrier ≃ₜ t.Carrier,
      Qf (fun z : I × t.Carrier => G z.1 z.2) ∧
      Qf (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
        (G a) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
      data.initial.map = G 1 ∘ j := by
  obtain ⟨G, hG, hGi, hzero, aKF, hfinal⟩ :=
    Homeomorph.q1h
      (fun i => (data.motions i).ambient)
      (fun i => (data.motions i).kkm)
      (fun i => (data.motions i).bp3)
      (fun i => (data.motions i).zero)
      (fun i => (data.motions i).region)
      (fun i => (data.motions i).mark)
      (fun k => (data.states k).map)
      (fun i hi => data.transitions ⟨i, hi⟩)
  exact ⟨G, hG, hGi, hzero, aKF,
    data.dYI.trans (hfinal.trans (congrArg (fun v => G 1 ∘ v) data.khp))⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "tubeSet" => aef.iG
theorem aH5.mSh
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {aqs a3C : Set E} [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    (old : aH5 e f aqs a3C R) (hf : e5 e f aqs)
    (he : j3 e R) (i : old.Index)
    (hball : c8 ℝ (old.pieces i) (old.pieces i ∩ a3C))
    (hin : MapsTo f aqs R) (cW : ∀ x ∈ aqs, f x ∈ frontier R ↔ x ∈ a3C) :
    ∃ D : eka old i,
      letI : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
      ∃ (a : I01 ≃ₜ old.pieces i) (b : I01 ≃ₜ (D.marks (.inr 2)).space)
        (sigma : C3 → (D.sample → ℝ × V3)) (τ : C3 → X),
        a.f8 ∧ b.f8 ∧
        (∀ t : I01, (b t : D.sample → ℝ × V3) = D.graph (f (a t))) ∧
        τ = (fun z ↦ (D.inverse z : X)) ∘ sigma ∧
        fF sigma tubeSet ∧ InjOn sigma tubeSet ∧
        sigma '' tubeSet = ((D.marks (.inl false)).ai9
          (D.marks (.inr 2))).space ∧
        MapsTo sigma tubeSet D.complex.space ∧
        (∀ t : I01, sigma ((0, 0), t) = b t) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          sigma z ∈ (D.marks (.inr j.castSucc)).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ z ∈ tubeSet, sigma z ∈ (D.marks (.inl true)).space ↔ z.2 = 0 ∨ z.2 = 1) ∧
        e5 e τ tubeSet ∧ InjOn τ tubeSet ∧ MapsTo τ tubeSet R ∧
        τ '' tubeSet = (fun z ↦ (D.inverse z : X)) ''
          ((D.marks (.inl false)).ai9 (D.marks (.inr 2))).space ∧
        (∀ t : I01, τ ((0, 0), t) = f (a t)) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          τ z ∈ f '' (D.source j.castSucc).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          τ z ∈ f '' (D.clips j.castSucc).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ z ∈ tubeSet, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
        τ '' tubeSet ⊆ D.core ∧
        (∀ x ∈ aqs, f x ∈ τ '' tubeSet →
          x ∈ (D.source 0).space ∪ (D.source 1).space) ∧
        ∀ x ∈ aqs, f x ∈ τ '' tubeSet →
          x ∈ (D.clips 0).space ∪ (D.clips 1).space := by
  classical
  obtain ⟨D, hD⟩ := old.mZv hf he i hball hin cW
  let _ : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
  obtain ⟨a, b, iG, ha, hb, ajU, atC, hgb, mJ, aer, rP⟩ := hD
  obtain ⟨sigma, oO, e2B, gaX, e2C, e2D, iVH⟩ :=
    rbQ
      (fun j : Fin 2 ↦ (D.marks (.inr j.castSucc)).space)
      iG ajU (fun t ↦ (b t : D.sample → ℝ × V3)) mJ aer rP
  let τ : C3 → X := (fun z ↦ (D.inverse z : X)) ∘ sigma
  have hNR : ((D.marks (.inl false)).ai9
      (D.marks (.inr 2))).space ⊆ (D.marks (.inl false)).space := by
    intro z hz
    have h := SimplicialComplex.zV
      ((D.marks (.inl false)).bJ4 (D.marks (.inr 2))) hz
    rwa [(D.marks (.inl false)).azA.aaN] at h
  have dxW : MapsTo sigma tubeSet (D.marks (.inl false)).space :=
    fun z hz ↦ hNR (gaX.subset (mem_image_of_mem sigma hz))
  have b3r : MapsTo sigma tubeSet D.complex.space := fun z hz ↦
    SimplicialComplex.zV (D.bh6 (.inl false)).1 (dxW hz)
  have f82 : e5 e τ tubeSet := by
    obtain ⟨L, hL, hLs, mZy⟩ := oO
    have h := D.bbs.afH L hL
      (show fF sigma L.space from ⟨L, hL, rfl, mZy⟩)
      (show MapsTo sigma L.space D.complex.space from hLs.symm ▸ b3r)
    exact hLs ▸ h
  have hτi : InjOn τ tubeSet := by
    intro x hx y hy hxy
    apply e2B hx hy
    have h := congrArg D.graph hxy
    change D.graph (D.inverse (sigma x)) = D.graph (D.inverse (sigma y)) at h
    rwa [D.aTX _ (b3r hx), D.aTX _ (b3r hy)] at h
  have hτR : MapsTo τ tubeSet R := fun z hz ↦
    (D.bRa D.duF (sigma z) (b3r hz)).mp (dxW hz)
  have iVI : τ '' tubeSet = (fun z ↦ (D.inverse z : X)) ''
      ((D.marks (.inl false)).ai9 (D.marks (.inr 2))).space := by
    rw [← gaX, ← image_comp]
  have hτC : τ '' tubeSet ⊆ D.core := by
    rintro _ ⟨z, _, rfl⟩
    exact (D.inverse (sigma z)).property
  have iVJ (j : Fin 2) (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ f '' (D.source j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 :=
    (D.bRa (D.cWk j.castSucc) (sigma z) (b3r hz)).symm.trans
      (e2D j z hz)
  have mZz (j : Fin 2) (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ f '' (D.clips j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    rw [← iVJ j z hz, (D.bbw j.castSucc).2.1]
    constructor
    · exact fun h ↦ image_mono inter_subset_left h
    · rintro ⟨x, hx, hfx⟩
      have hxC : f x ∈ D.core := hfx.symm ▸
        (show τ z ∈ D.core from (D.inverse (sigma z)).property)
      exact ⟨x, ⟨hx, hxC⟩, hfx⟩
  have bzf (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 :=
    (D.bRa D.dJy (sigma z) (b3r hz)).symm.trans (iVH z hz)
  have hpre (x : E) (hx : x ∈ aqs) (hfx : f x ∈ τ '' tubeSet) :
      x ∈ (D.source 0).space ∪ (D.source 1).space :=
    D.b3s x hx (D.bem (hτC hfx))
  refine ⟨D, a, b, sigma, τ, ha, hb, atC, rfl, oO, e2B, gaX, b3r,
    e2C, e2D, iVH, f82, hτi, hτR, iVI, ?_, iVJ, mZz,
    bzf, hτC, hpre, ?_⟩
  · intro t
    change (D.inverse (sigma ((0, 0), t)) : X) = f (a t)
    rw [e2C]
    exact hgb t
  · intro x hx hfx
    rw [(D.bbw 0).2.1, (D.bbw 1).2.1]
    exact (hpre x hx hfx).elim (fun h ↦ Or.inl ⟨h, hτC hfx⟩)
      (fun h ↦ Or.inr ⟨h, hτC hfx⟩)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "I" => unitInterval
local notation "V3" => (Fin 3 → ℝ)
theorem j3.actX
    {E X ι : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R S : Set X}
    (he : j3 e R) (hR : Qe R) (hconn : IsConnected R)
    (hSB : S ⊆ frontier R) (hS : IsClopen ((Subtype.val : frontier R → X) ⁻¹' S))
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (F : E → X) (hF : e5 e F A.space)
    (H : A.space ≃ₜ S) (aos : ∀ x : A.space, F x = (H x : X))
    (G : I → A.space ≃ₜ A.space)
    (hG : Qf (fun z : I × A.space => G z.1 z.2))
    (hGi : Qf (fun z : I × A.space => (G z.1).symm z.2))
    (hG0 : G 0 = Homeomorph.refl A.space)
    (track : ℝ × E → E)
    (bnK : fF track (Icc (0 : ℝ) 1 ×ˢ A.space))
    (hvalue : ∀ t : I, ∀ x : A.space, track ((t : ℝ), x) = (G t x : E)) :
    ∃ M : I → R ≃ₜ R,
      Qf (fun z : I × R => M z.1 z.2) ∧
      Qf (fun z : I × R => (M z.1).symm z.2) ∧
      M 0 = Homeomorph.refl R ∧
      (∀ t, bbz e e (M t)) ∧
      (∀ t (x : A.space),
        (M t ⟨H x, he.closed.frontier_subset (hSB (H x).property)⟩ : X) = H (G t x)) ∧
      (∀ t (x : R), (x : X) ∈ frontier R → (x : X) ∉ S → M t x = x) ∧
      ∀ t (x : R), (M t x : X) ∈ frontier R ↔ (x : X) ∈ frontier R := by
  obtain ⟨s, K, HB, c, delta, hK, hd, _, hc, hci, _, _, hb, extend⟩ :=
    br8.rve he hR
      (he.cDZ hconn).nonempty isOpen_univ (subset_univ _)
  have bbZ : InjOn c (K.space ×ˢ Icc (0 : ℝ) delta) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  obtain ⟨L, Q, hL, hLK, hQ, bwP, hclopen, hmark⟩ :=
    actU he.compatible hSB hS HB hd.le c hc bbZ hb
      A hA F hF H aos
  obtain ⟨G₁, act1, hc₁, efv, bIb, act2, dKo, hconj⟩ :=
    actO hL Q hQ G hG hGi hG0 track bnK hvalue
  obtain ⟨G₂, act3, hc₂, hci₂, dOk, act5, act6, hon, hoff⟩ :=
    actQ hK hL hLK hclopen G₁ hc₁ efv bIb
      act1 act2 dKo
  obtain ⟨M, hMc, hMci, hM0, cEZ, o9, _, _, _⟩ :=
    extend G₂ hc₂ hci₂ (fun x => by rw [dOk]; rfl) act3 act5 act6
  have dSB (x : A.space) : (HB ⟨Q x, hLK (Q x).property⟩ : X) = H x :=
    (hb ⟨Q x, hLK (Q x).property⟩).symm.trans (bwP x)
  have mN7 (t : I) (x : A.space) :
      (M t ⟨H x, he.closed.frontier_subset (hSB (H x).property)⟩ : X) = H (G t x) := by
    have anc : (⟨HB ⟨Q x, hLK (Q x).property⟩,
        he.closed.frontier_subset (HB ⟨Q x, hLK (Q x).property⟩).property⟩ : R) =
        ⟨H x, he.closed.frontier_subset (hSB (H x).property)⟩ := Subtype.ext (dSB x)
    rw [← anc, o9]
    have aR1 : G₂ t ⟨Q x, hLK (Q x).property⟩ =
        (⟨Q (G t x), hLK (Q (G t x)).property⟩ : K.space) := by
      apply Subtype.ext
      exact (hon t (Q x)).trans (congrArg Subtype.val (hconj t x))
    rw [aR1]
    exact dSB (G t x)
  have iQn (t : I) (x : R) (hx : (x : X) ∈ frontier R) (hxS : (x : X) ∉ S) :
      M t x = x := by
    let z : K.space := HB.symm ⟨x, hx⟩
    have aB0 : (HB z : X) = x := congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩)
    have byN : (z : s → ℝ × V3) ∉ L.space := by
      intro hz
      exact hxS (aB0 ▸ (hmark z).mp hz)
    apply Subtype.ext
    have anc : (⟨HB z, he.closed.frontier_subset (HB z).property⟩ : R) = x :=
      Subtype.ext aB0
    rw [← anc, o9, hoff t z byN]
  refine ⟨M, hMc, hMci, hM0, cEZ, mN7, iQn, ?_⟩
  intro t x
  constructor
  · intro hx
    let z : K.space := (G₂ t).symm (HB.symm ⟨M t x, hx⟩)
    have hMx : (M t ⟨HB z, he.closed.frontier_subset (HB z).property⟩ : X) = M t x := by
      rw [o9]
      change (HB (G₂ t ((G₂ t).symm (HB.symm ⟨M t x, hx⟩))) : X) = M t x
      rw [(G₂ t).apply_symm_apply, HB.apply_symm_apply]
    have hxval := congrArg Subtype.val ((M t).injective (Subtype.ext hMx))
    exact hxval ▸ (HB z).property
  · intro hx
    let z : K.space := HB.symm ⟨x, hx⟩
    have aB0 : (HB z : X) = x := congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩)
    have anc : (⟨HB z, he.closed.frontier_subset (HB z).property⟩ : R) = x :=
      Subtype.ext aB0
    rw [← anc, o9]
    exact (HB (G₂ t z)).property
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acsM
    {D X ι : Type*} [Qc D] [Qd ℝ D] [FiniteDimensional ℝ D]
    [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S T : Set X}
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ D) (hK : K.faces.Finite)
    {g : D → X} (hg : e5 e g K.space) (hgi : InjOn g K.space)
    (P : Set D) (hPK : P ⊆ K.space) (hfinite : (P ∩ g ⁻¹' S).Finite)
    (abp : ∀ x ∈ P, g x ∈ S → Nonempty (aes e S T (g x) false))
    {U : Set X} (hU : IsOpen U) (hPU : g '' (P ∩ g ⁻¹' S) ⊆ U) :
    ∃ (N : SimplicialComplex ℝ D) (F : X ≃ₜ X) (A : Set X),
      N.faces.Finite ∧ N.aqi K ∧ Qe A ∧ A ⊆ U ∧ EqOn F id Aᶜ ∧
      (∀ i j, (e i).symm.trans (F.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (F.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧ F ⁻¹' T = T ∧
      Disjoint (F '' S) (g '' N.vertices ∩ g '' P) ∧
      ∀ a ∈ N.faces, a.card = 2 → convexHull ℝ (a : Set D) ⊆ P →
        (F '' S ∩ (g '' convexHull ℝ (a : Set D))).Finite ∧
          apP e (F '' S) N g a := by
  classical
  let I := P ∩ g ⁻¹' S
  let : Fintype I := hfinite.fintype
  let C (x : I) := (abp x x.property.1 x.property.2).some
  obtain ⟨V, hV, fyL⟩ := (hfinite.image g).t2_separation
  let U₀ (x : I) := V (g x) ∩ U
  have hU₀ (x : I) : IsOpen (U₀ x) := (hV (g x)).2.inter hU
  have lwl (x : I) : g x ∈ U₀ x :=
    ⟨(hV (g x)).1, hPU (mem_image_of_mem g x.property)⟩
  have dIz : Pairwise (fun x y : I => Disjoint (U₀ x) (U₀ y)) := by
    intro x y hxy
    exact (fyL (mem_image_of_mem g x.property) (mem_image_of_mem g y.property)
      (fun h => hxy (Subtype.ext (hgi (hPK x.property.1) (hPK y.property.1) h)))).mono
        inter_subset_left inter_subset_left
  choose r J O A W hr hJ hJK hO xQ hOU hA hAO hW hxW hWO aH8 aTi acg using
    fun x : I => acsN he K hK hg hgi
      ⟨x, hPK x.property.1⟩ (C x) (hU₀ x) (lwl x)
  have blM : Pairwise (fun x y => Disjoint (O x) (O y)) := by
    intro x y hxy
    exact (dIz hxy).mono ((hOU x).trans inter_subset_left) ((hOU y).trans inter_subset_left)
  have hAU (i : I) : A i ⊆ U :=
    (hAO i).trans ((hOU i).trans (inter_subset_left.trans inter_subset_right))
  have hxA (i : I) : g i ∈ A i := by
    rw [aH8 i]
    let Q := (C i).chart.trans (C i).coordinates
    have hxQ : g i ∈ Q.source := ⟨(C i).a3y, (C i).bnt⟩
    refine ⟨0, Metric.mem_closedBall_self (hr i).le, ?_⟩
    change Q.symm 0 = g i
    rw [← (C i).center_zero]
    exact Q.left_inv hxQ
  obtain ⟨M, hM, hMK, hMJ⟩ := bh9.acsO K hK
    Finset.univ J (fun i _ => hJ i) (fun i _ => hJK i)
  have hgM : Qg g M.space := hMK.aaN.symm ▸ hg.continuousOn
  obtain ⟨N, hN, hNM, ac6⟩ := bh9.acsL
    M hM hgM A O (fun i => (hA i).isClosed) hO hAO blM
  have hNK := hNM.trans hMK
  choose c G hc hfix hPL hInv hT awY k9 kO hnew hmarks using
    fun i : I => acg i N hN (hNM.trans (hMJ i (Finset.mem_univ i))) 1 zero_lt_one
  obtain ⟨F, Z, hZ, hZA, arE, hFG, akw, auc, acsP⟩ :=
    acsQ hcover he Finset.univ O A G
      (fun i _ j _ hij => blM hij) (fun i _ => hA i) (fun i _ => hAO i)
      (fun i _ => hfix i) (fun i _ => hPL i) (fun i _ => hInv i)
  have nfh : Z ⊆ ⋃ i, A i := by simpa only [Finset.mem_univ, iUnion_true] using hZA
  have ksd (i : I) : EqOn F (G i) (O i) := hFG i (Finset.mem_univ i)
  have hGU (i : I) : G i ⁻¹' O i = O i :=
    (G i).injective.fwc
      (fun y hy => hfix i (fun h => hy (hAO i h)))
  have hlocal (i : I) (y : X) (hy : y ∈ O i) : y ∈ F '' S ↔ y ∈ G i '' S :=
    nfi F (G i) (ksd i) (hGU i) hy
  have acsR : S ∩ g '' P ⊆ ⋃ i, W i := by
    rintro y ⟨hyS, x, hxP, rfl⟩
    exact mem_iUnion.mpr ⟨⟨x, hxP, hyS⟩, hxW ⟨x, hxP, hyS⟩⟩
  have acsS : S ∩ g '' P ⊆ ⋃ i, A i := by
    rintro y ⟨hyS, x, hxP, rfl⟩
    exact mem_iUnion.mpr ⟨⟨x, hxP, hyS⟩, hxA ⟨x, hxP, hyS⟩⟩
  have acsT (i : I) : ((G i '' S) \ S) ⊆ A i := by
    rintro y ⟨hy, hyn⟩
    by_contra hn
    obtain ⟨x, hx, hxy⟩ := hy
    exact hyn (((G i).injective (hxy.trans (hfix i hn).symm)) ▸ hx)
  have cf0 := rAk F G O A W nfh hAO
    arE hfix ksd hnew acsR
  have acsU := rAk F G O A A nfh hAO
    arE hfix ksd acsT acsS
  have aeu := acsV F G O A W hAO hWO
    hfix ksd cf0 kO
  refine ⟨N, F, Z, hN, hNK, hZ, ?_, arE, akw, auc,
    acsP T (fun i _ => hT i), aeu, ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (nfh hy)
    exact hAU i hi
  · intro a ha hcard haP
    by_cases nZ : (F '' S ∩ (g '' convexHull ℝ (a : Set D))).Nonempty
    swap
    · have heq := Set.not_nonempty_iff_eq_empty.mp nZ
      refine ⟨by rw [heq]; exact finite_empty, ?_⟩
      intro y hy
      simp only [heq, mem_empty_iff_false] at hy
    obtain ⟨y, hyS, x, hxa, hxy⟩ := nZ
    have hyP : y ∈ g '' P := ⟨x, haP hxa, hxy⟩
    obtain ⟨i, hyA⟩ := mem_iUnion.mp (acsU ⟨hyS, hyP⟩)
    have hmaps := ac6 i a ha ⟨y, ⟨x, hxa, hxy⟩, hyA⟩
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
    have hpe : p ∈ convexHull ℝ (({p, q} : Finset D) : Set D) := subset_convexHull ℝ _ (by simp)
    have hqe : q ∈ convexHull ℝ (({p, q} : Finset D) : Set D) := subset_convexHull ℝ _ (by simp)
    have hpO := hmaps {p, q} ha (Subset.refl _) hpe
    have hqO := hmaps {p, q} ha (Subset.refl _) hqe
    have hpF : g p ∉ F '' S := fun h => disjoint_left.mp aeu h
      ⟨mem_image_of_mem g (N.ala ha (by simp)), mem_image_of_mem g (haP hpe)⟩
    have hqF : g q ∉ F '' S := fun h => disjoint_left.mp aeu h
      ⟨mem_image_of_mem g (N.ala ha (by simp)), mem_image_of_mem g (haP hqe)⟩
    have hpG : g p ∉ G i '' S := fun h => hpF ((hlocal i _ hpO).mpr h)
    have hqG : g q ∉ G i '' S := fun h => hqF ((hlocal i _ hqO).mpr h)
    obtain ⟨acsW, acsX⟩ := acsY
      (C i) (r i) (c i) (by simpa only [Bool.false_eq_true, false_implies, and_true] using awY i)
      N ha hpG hqG (by
        intro t ht hat
        exact ⟨fun z hz => (hOU i (hmaps t ht hat hz)).2,
          k9 i t ht (hmaps t ht hat)⟩)
    have acsZ : (G i '' S ∩ (g '' convexHull ℝ (({p, q} : Finset D) : Set D))).Finite := by
      simpa only [Finset.coe_pair] using acsW
    exact acs0 acsZ acsX (hO i)
      (by rintro z ⟨v, hv, rfl⟩; exact hmaps {p, q} ha (Subset.refl _) hv)
      (fun z hz => (hlocal i z hz).symm)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO.Annuli
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acrz :
    IsPreconnected (Ann \ frontier Ann) := by
  let : PreconnectedSpace (Ioo (-1 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hmap : Qf (fun p : Circle × Ioo (-1 : ℝ) 1 =>
      aen 8 (by norm_num) (p.1, p.2)) :=
    (rAn         (L := 8) (d := 1)
      (by norm_num) (by norm_num) (by norm_num)).continuous
  have hpre := isPreconnected_range hmap
  rw [m59 (by norm_num) (by norm_num) (by norm_num)] at hpre
  have heq : Ann \ frontier Ann = depth 8 ⁻¹' Ioo (-1) 1 := by
    ext x
    change (x ∈ Ann ∧ x ∉ frontier Ann) ↔ -1 < depth 8 x ∧ depth 8 x < 1
    rw [arO, bzm]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hne⟩
      exact ⟨lt_of_le_of_ne hlo (fun h => hne (Or.inl h.symm)),
        lt_of_le_of_ne hhi (fun h => hne (Or.inr h))⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨⟨hlo.le, hhi.le⟩, fun h => h.elim
        (fun hh => hlo.ne' hh) (fun hh => hhi.ne hh)⟩
  exact heq.symm ▸ hpre
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY
open PoincareMT.aY.dO PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
theorem acrx
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {R : Set X} {mark : Bool → Set X}
    (Source K : SimplicialComplex ℝ P2) (axH : Source.faces.Finite) (hK : K.faces.Finite)
    (actq : Source.space = Ann)
    {f g : P2 → X} (hf : Qg f Source.space) (hfi : InjOn f Source.space)
    (hg : Qg g K.space)
    (kZ : ∀ x ∈ Source.space, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hmark : ∀ b z, f (ab3 b z) ∈ mark b)
    (fq : ∀ x ∈ K.space, g x ∈ frontier R → g x ∈ f '' Source.space →
      ∃ C : aes e (f '' Source.space) (g '' K.space) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2) :
    ∃ a : Bool → X,
      (∀ b, a b ∈ mark b) ∧ (∀ b, a b ∈ f '' Source.space ∩ frontier R) ∧
      Disjoint (range a) (g '' K.space) ∧ IsClosed (range a) := by
  classical
  let cnC := (f '' Source.space ∩ g '' K.space) ∩ frontier R
  have hS : IsClosed (f '' Source.space) :=
    ((Source.adC axH).image_of_continuousOn hf).isClosed
  have hcompact : Qe cnC :=
    (((K.adC hK).image_of_continuousOn hg).inter_left hS).inter_right
      isClosed_frontier
  have hfinite : cnC.Finite := acq3 hcompact (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy.1.2
    obtain ⟨C, hC⟩ := fq x hx hy.2 hy.1.1
    exact ⟨C, C.f60 hC⟩)
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let : Infinite (Ico (0 : ℝ) (0 + 4 * 8)) := Ico.infinite (by norm_num)
  let : Infinite Circle := Infinite.of_injective (AddCircle.equivIco (4 * (8 : ℝ)) 0).symm
    (AddCircle.equivIco (4 * (8 : ℝ)) 0).symm.injective
  have ksf (b : Bool) (z : Circle) :
      (ab3 b z : P2) ∈ Source.space := actq.symm.subset (ab3 b z).property
  have hinj (b : Bool) : Function.Injective (fun z : Circle => f (ab3 b z)) := by
    intro z w h
    exact acq2 b (Subtype.ext (hfi (ksf b z) (ksf b w) h))
  have hex (b : Bool) : ∃ z : Circle, f (ab3 b z) ∉ cnC := by
    obtain ⟨z, _, hz⟩ := (Set.infinite_univ (α := Circle)).exists_notMem_finite
      (hfinite.preimage (hinj b).injOn)
    exact ⟨z, hz⟩
  choose z hz using hex
  let a (b : Bool) := f (ab3 b (z b))
  have ha (b : Bool) : a b ∈ f '' Source.space ∩ frontier R :=
    ⟨mem_image_of_mem f (ksf b (z b)),
      (kZ _ (ksf b (z b))).mpr (iUo b (z b))⟩
  refine ⟨a, fun b => hmark b (z b), ha, disjoint_left.mpr ?_, (Set.finite_range a).isClosed⟩
  rintro y ⟨b, rfl⟩ hy
  exact hz b ⟨⟨(ha b).1, hy⟩, (ha b).2⟩
end PoincareMT.aY
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private theorem acq9
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hbound : ∀ a ∈ J.faces, a.card ≤ 2) {f : V3 → V3}
    (hf : J.n9 f) :
    ∃ Q : Finset (AffineSubspace ℝ V3),
      (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
      ∀ x ∈ f '' J.space, ∃ L ∈ Q, x ∈ L := by
  classical
  let line (a : Finset V3) := affineSpan ℝ (a.image f : Set V3)
  refine ⟨hJ.toFinset.image line, ?_, ?_⟩
  · intro L hL
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
    have haJ := hJ.mem_toFinset.mp ha
    exact cUY ((J.nonempty_of_mem_faces haJ).image f)
      (Finset.card_image_le.trans (hbound a haJ))
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := SimplicialComplex.mem_space_iff.mp hy
    refine ⟨line a, Finset.mem_image.mpr ⟨a, hJ.mem_toFinset.mpr ha, rfl⟩, ?_⟩
    apply convexHull_subset_affineSpan (s := (a.image f : Set V3))
    rw [Finset.coe_image, ← hf.image_convexHull ha]
    exact mem_image_of_mem f hya
private theorem acra
    {X : Type*} [Qb X]
    (I B Q : Qa X V3)
    (hB : I.symm.trans B ∈ jz V3)
    (hQ : I.symm.trans Q ∈ jz V3)
    {y : X} (hyI : y ∈ I.source) (hyB : y ∈ B.source) (hyQ : y ∈ Q.source)
    (D : Set X) (N : Set V3) (hyN : B y ∈ interior N)
    (J : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJs : J.space = (B '' (D ∩ B.source)) ∩ N)
    (hbound : ∀ a ∈ J.faces, a.card ≤ 2) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      (∀ A ∈ L, finrank ℝ A.direction ≤ 1) ∧
      ∀ x ∈ (Q '' (D ∩ Q.source)) ∩ U, ∃ A ∈ L, x ∈ A := by
  classical
  let C := (I.symm.trans B).symm.trans (I.symm.trans Q)
  have hC : C ∈ jz V3 :=
    (jz V3).trans ((jz V3).symm hB) hQ
  have hyC : B y ∈ C.source := by
    change (B y ∈ B.target ∧ B.symm (B y) ∈ I.source) ∧
      (I (B.symm (B y)) ∈ I.target ∧ I.symm (I (B.symm (B y))) ∈ Q.source)
    simpa only [B.left_inv hyB, I.left_inv hyI] using
      And.intro (And.intro (B.map_source hyB) hyI) (And.intro (I.map_source hyI) hyQ)
  have hCy : C (B y) = Q y := by
    change Q (I.symm (I (B.symm (B y)))) = Q y
    rw [B.left_inv hyB, I.left_inv hyI]
  have bB9 (x : V3) (hx : x ∈ C.target) : C.symm x = B (Q.symm x) := by
    change B (I.symm (I (Q.symm x))) = B (Q.symm x)
    rw [I.left_inv hx.1.2]
  obtain ⟨R, hR, hyR, _, hfR⟩ :=
    ((aTW V3 C).mp hC).1 (B y) hyC
  obtain ⟨K, hK, hKs⟩ := J.a2f R hJ hR
  have hfK : fF C K.space :=
    (hfR.afb hR).restrict K hK (hKs.subset.trans inter_subset_right)
  obtain ⟨M, hM, hMs, hfM⟩ := hfK
  have fY3 (a : Finset V3) (ha : a ∈ M.faces) : a.card ≤ 2 :=
    M.dta J hJ ha
      ((M.convexHull_subset_space ha).trans
        (hMs.subset.trans (hKs.subset.trans inter_subset_left))) hbound
  obtain ⟨L, hL, hcover⟩ := acq9 M hM fY3 hfM
  let U := C.target ∩ C.symm ⁻¹' (interior N ∩ interior R.space)
  have hU : IsOpen U := C.symm.isOpen_inter_preimage (isOpen_interior.inter isOpen_interior)
  have hyU : Q y ∈ U := by
    have htarget : Q y ∈ C.target := hCy ▸ C.map_source hyC
    refine ⟨htarget, ?_⟩
    change C.symm (Q y) ∈ interior N ∩ interior R.space
    rw [← hCy, C.left_inv hyC]
    exact ⟨hyN, hyR⟩
  refine ⟨U, L, hU, hyU, fun _ hx => hx.1.1.1, hL, ?_⟩
  rintro x ⟨⟨z, ⟨hzD, hzQ⟩, rfl⟩, hxU⟩
  have hzI : z ∈ I.source := by
    have hh := hxU.1.1.2
    change Q.symm (Q z) ∈ I.source at hh
    rwa [Q.left_inv hzQ] at hh
  have hzB : z ∈ B.source := by
    have hh := hxU.1.2.2
    change I.symm (I (Q.symm (Q z))) ∈ B.source at hh
    rwa [Q.left_inv hzQ, I.left_inv hzI] at hh
  have wL : C.symm (Q z) = B z := by rw [bB9 _ hxU.1, Q.left_inv hzQ]
  apply hcover (Q z)
  refine ⟨C.symm (Q z), hMs.symm.subset (hKs.symm.subset ?_), C.right_inv hxU.1⟩
  exact ⟨hJs.symm.subset ⟨⟨z, ⟨hzD, hzB⟩, wL.symm⟩,
    interior_subset hxU.2.1⟩, interior_subset hxU.2.2⟩
theorem apP.acrb
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hcover : ∀ y ∈ S, ∃ i, y ∈ (e i).source)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hyQ : y ∈ Q.source) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      (∀ A ∈ L, finrank ℝ A.direction ≤ 1) ∧
      ∀ x ∈ (Q '' (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E)) ∩ Q.source)) ∩ U,
        ∃ A ∈ L, x ∈ A := by
  obtain ⟨B, z, r, N, J, hB, hyB, _, _, _, _, _, _, _, _, hyN, _, hJ, _, hJs, _, hJc⟩ :=
    h.aaya hgi hSV hpq hwp hwq ht hy
  obtain ⟨i, hye⟩ := hcover y hy.1
  exact acra (e i) B Q (hB i) (hQ i)
    hye hyB hyQ (S ∩ (g '' convexHull ℝ ({w, p, q} : Set E))) N.space hyN J hJ hJs hJc
theorem apP.qQA
    {E X ι : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X]
    {e : ι → Qa X V3} {S : Set X}
    {K : SimplicialComplex ℝ E} {g : E → X} {p q w : E}
    (h : apP e S K g {p, q})
    (hcover : ∀ y ∈ S, ∃ i, y ∈ (e i).source)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q)
    (ht : ({w, p, q} : Finset E) ∈ K.faces)
    {y : X} (hy : y ∈ S ∩ (g '' segment ℝ p q))
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ ({w, p, q} : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ ({w, p, q} : Set E))) :
    ∃ (U : Set V3) (L : Finset (AffineSubspace ℝ V3)),
      IsOpen U ∧ Q y ∈ U ∧ U ⊆ Q.target ∧
      (∀ B ∈ L, finrank ℝ B.direction ≤ 1) ∧
      ∀ x ∈ (Q '' (S ∩ Q.source) ∩
        convexHull ℝ (A '' ({w, p, q} : Set E))) ∩ U, ∃ B ∈ L, x ∈ B := by
  have acW : segment ℝ p q ⊆ convexHull ℝ ({w, p, q} : Set E) := by
    rw [← convexHull_pair]
    exact convexHull_mono (by intro x hx; exact Or.inr hx)
  have hyQ : y ∈ Q.source := by
    obtain ⟨x, hx, rfl⟩ := hy.2
    exact hmap (acW hx)
  obtain ⟨U, L, hU, hyU, hUQ, hL, hcover⟩ :=
    h.acrb hcover hgi hSV hpq hwp hwq ht hy Q hQ hyQ
  have himage : convexHull ℝ (A '' ({w, p, q} : Set E)) =
      (Q ∘ g) '' convexHull ℝ ({w, p, q} : Set E) :=
    (A.toAffineMap.image_convexHull _).symm.trans (image_congr hA).symm
  refine ⟨U, L, hU, hyU, hUQ, hL, ?_⟩
  rintro x ⟨⟨⟨z, ⟨hzS, hzQ⟩, hzx⟩, hxt⟩, hxU⟩
  obtain ⟨u, hu, hux⟩ := himage.subset hxt
  have huz : g u = z := Q.injOn (hmap hu) hzQ (hux.trans hzx.symm)
  exact hcover x ⟨⟨z, ⟨⟨hzS, u, hu, huz⟩, hzQ⟩, hzx⟩, hxU⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
namespace uY
def wR (P : uY e R j) : Set X :=
  P.map '' (D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2))
def acw (P : uY e R j) : Set X :=
  P.map '' (D ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))
def agy (P : uY e R j) : Set X :=
  P.map '' (D ×ˢ ({-(1 / 2 : ℝ), 1 / 2} : Set ℝ))
def vY (P : uY e R j) : Set X := R \ P.acw
theorem b7A (P : uY e R j) :
    P.wR \ P.acw = P.agy := by
  have kL : D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ D ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
    refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
    have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
      by_contra hn
      push Not at hn
      exact hnot ⟨z, ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm hn.1),
        lt_of_le_of_ne hz.2.2 hn.2⟩, rfl⟩
    simpa only [mem_insert_iff, mem_singleton_iff] using ht
  · rintro ⟨z, hz, rfl⟩
    have ht : z.2 = -(1 / 2 : ℝ) ∨ z.2 = 1 / 2 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hz.2
    have cy5 : z ∈ D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      refine ⟨hz.1, ?_⟩
      rcases ht with ht | ht <;> rw [ht] <;> norm_num
    refine ⟨⟨z, cy5, rfl⟩, ?_⟩
    rintro ⟨w, hw, hwz⟩
    have heq := P.injective (kL ⟨hw.1, Ioo_subset_Icc_self hw.2⟩)
      (kL cy5) hwz
    subst w
    rcases ht with ht | ht <;> linarith [hw.2.1, hw.2.2]
theorem a9y [T2Space X] (P : uY e R j)
    (hR : Qe R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    Qe P.vY ∧
      interior P.vY = interior R \ P.wR ∧
      frontier P.vY = (frontier R \ P.acw) ∪ P.agy ∧
      P.wR ∩ P.vY = P.agy ∧
      P.wR ∪ P.vY = R ∧
      (interior P.vY).Nonempty := by
  have kL : D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ D ×ˢ I := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hCR : P.wR ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside (kL hz)
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hCU : interior P.wR ⊆ P.acw := by
    change interior (P.map '' (D ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2))) ⊆ _
    rw [P.nc8 (by norm_num : (1 / 2 : ℝ) < 1) hopen]
    exact image_mono (prod_mono ball_subset_closedBall subset_rfl)
  have hC : IsClosed P.wR := (P.brI
    (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
  have ndq : closure (interior P.wR) = P.wR :=
    P.rwm (by norm_num) (by norm_num) hopen
  obtain ⟨hclosed, hint, cW, adq, hcover⟩ :=
    rka hR.isClosed hC hCR hUC hCU ndq hopen
      P.b7A
  refine ⟨hR.of_isClosed_subset hclosed sdiff_subset, hint, cW, adq, hcover, ?_⟩
  change (interior (R \ P.acw)).Nonempty
  rw [hint]
  let z : V2 × ℝ := (0, 3 / 4)
  have hz : z ∈ D ×ˢ I := ⟨mem_closedBall_self zero_le_one, by norm_num [z]⟩
  have hzR : P.map z ∈ interior R := by
    apply (mem_interior_iff_notMem_frontier (P.inside hz)).mpr
    intro h
    have hq := (P.proper z hz).mp h
    norm_num [z, mem_sphere_zero_iff_norm] at hq
  refine ⟨P.map z, hzR, ?_⟩
  rintro ⟨w, hw, hwz⟩
  have ht := congrArg Prod.snd (P.injective (kL hw) hz hwz)
  change w.2 = 3 / 4 at ht
  linarith [hw.2.2]
theorem acid (P : uY e R j) :
    Disjoint (P.map '' (D ×ˢ ({-(1 / 2 : ℝ)} : Set ℝ)))
      (P.map '' (D ×ˢ ({1 / 2} : Set ℝ))) := by
  apply disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  have hzt : z.2 = -(1 / 2 : ℝ) := hz.2
  have hwt : w.2 = (1 / 2 : ℝ) := hw.2
  have hzI : z ∈ D ×ˢ I := ⟨hz.1, by rw [hzt]; norm_num⟩
  have hwI : w ∈ D ×ˢ I := ⟨hw.1, by rw [hwt]; norm_num⟩
  have ht := congrArg Prod.snd (P.injective hwI hzI hwz)
  linarith
end uY
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
open Classical in
noncomputable def ad3 (s : Finset (T.index → ℝ × V3)) :
    Set (T.index → ℝ × V3) :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (T.ambient.m6 s).space ∩ (T.marked 0).space
open Classical in
noncomputable def ak6 (s : Finset (T.index → ℝ × V3)) :
    Set (T.index → ℝ × V3) :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (((T.ambient.m6 s).link (s.centroid ℝ id)).space ∩
    (T.marked 0).space) ∪ ((T.ambient.m6 s).space ∩ (T.marked 1).space)
open Classical in
theorem eEc (s : Finset (T.index → ℝ × V3)) :
    let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
    T.ad3 s ∩ (T.marked 2).space = ((T.marked 2).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  have hND := T.ambient.aQO
    (T.marked 2) (T.arG 2) s
  change ((T.ambient.m6 s).space ∩ (T.marked 0).space) ∩
    (T.marked 2).space = ((T.marked 2).m6 s).space
  ext x
  constructor
  · exact fun hx => hND.subset ⟨hx.1.1, hx.2⟩
  · intro hx
    obtain ⟨hxN, hxD⟩ := hND.symm.subset hx
    exact ⟨⟨hxN, T.fyk hxD⟩, hxD⟩
open Classical in
theorem kpJ (s : Finset (T.index → ℝ × V3)) :
    let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
    let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
    ((T.marked 2).m6 s).space ∩ (T.marked 1).space =
      ((T.marked 3).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  change ((T.marked 2).m6 s).space ∩ (T.marked 1).space = _
  rw [← T.ambient.aQO
    (T.marked 2) (T.arG 2) s, inter_assoc, T.gX7]
  exact T.ambient.aQO
    (T.marked 3) (T.arG 3) s
open Classical in
theorem m3L {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) :
    let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
    let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
    T.ak6 s ∩ (T.marked 2).space =
      (((T.marked 2).m6 s).link (s.centroid ℝ id)).space ∪
        ((T.marked 3).m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  let N := T.ambient.m6 s
  let L := (T.marked 2).m6 s
  let cs := s.centroid ℝ id
  have hND : N.space ∩ (T.marked 2).space = L.space :=
    T.ambient.aQO (T.marked 2) (T.arG 2) s
  have hLN : L ≤ N :=
    T.ambient.bG0 (T.marked 2) (T.arG 2) s
  have ace : (L.link cs).space = L.space ∩ (N.link cs).space :=
    SimplicialComplex.cEv N L hLN cs
      ((T.marked 2).bpt hs)
  have hNL : (N.link cs).space ⊆ N.space :=
    SimplicialComplex.zV (show N.link cs ≤ N from fun _ ht => ht.1)
  have lW : T.ak6 s ∩ (T.marked 2).space =
      (L.link cs).space ∪ (L.space ∩ (T.marked 1).space) := by
    change (((N.link cs).space ∩ (T.marked 0).space) ∪
        (N.space ∩ (T.marked 1).space)) ∩ (T.marked 2).space = _
    ext x
    constructor
    · intro hx
      rcases hx.1 with hxL | hxB
      · exact Or.inl (ace.symm.subset ⟨hND.subset ⟨hNL hxL.1, hx.2⟩, hxL.1⟩)
      · exact Or.inr ⟨hND.subset ⟨hxB.1, hx.2⟩, hxB.2⟩
    · rintro (hxL | hxB)
      · obtain ⟨hxD, hxN⟩ := ace.subset hxL
        have h := hND.symm.subset hxD
        exact ⟨Or.inl ⟨hxN, T.fyk h.2⟩, h.2⟩
      · have h := hND.symm.subset hxB.1
        exact ⟨Or.inr ⟨h.1, hxB.2⟩, h.2⟩
  exact lW.trans (congrArg (fun B => (L.link cs).space ∪ B) (T.kpJ s))
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem acGy :
    (fun x => (T.inverse x : X)) '' (T.marked 0).space = R := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (T.ejJ
      (SimplicialComplex.zV (T.arG 0) hx)).mpr hx
  · intro y hy
    have hyC : y ∈ T.neighborhood := interior_subset (T.cWG hy)
    have hFy : T.graph y ∈ (T.marked 0).space :=
      T.dZX.symm.subset ⟨y, hy, rfl⟩
    refine ⟨T.graph y, hFy, ?_⟩
    change (T.inverse (T.graph y) : X) = y
    rw [← T.dFC ⟨y, hyC⟩, T.inverse_eq (T.model ⟨y, hyC⟩),
      T.model.symm_apply_apply]
include T in
theorem acGz : Qe R := by
  rw [← T.acGy]
  exact ((T.marked 0).adC (T.aDd 0)).image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn
      (T.b6b.mono (SimplicialComplex.zV (T.arG 0))))
variable [T2Space X]
include T in
theorem rqi : IsClosed R := T.acGz.isClosed
theorem m9h : (T.marked 1).space ⊆ (T.marked 0).space := by
  rw [T.bh4, T.dZX]
  exact image_mono T.rqi.frontier_subset
end PoincareMT.aY.aoJ
end
section
open Set Metric Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem iWO
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (hsQ : s ∈ (T.marked 3).faces) :
    ∃ t ∈ (T.marked 2).faces, s ⊆ t ∧ t.card = 3 ∧
      ∀ v ∈ (T.marked 2).faces, s ⊆ v → v.card = 3 → v = t := by
  classical
  let K := T.marked 2
  have hf : K.n9 T.parameter :=
    fun t ht => T.bYV t (T.arG 2 ht)
  obtain ⟨hi, himage⟩ := T.i0l
  let L := hf.afc hi
  let q := s.image T.parameter
  have hLs : L.space = D := (hf.akX hi).trans himage
  have hq : q ∈ L.faces :=
    (hf.aNm hi (K.subset_space hs)).mpr hs
  have hqc : q.card = Module.finrank ℝ V2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hscard] using
      (Finset.card_image_iff.mpr (hi.mono (K.subset_space hs)))
  have aCe : convexHull ℝ (q : Set V2) ⊆ frontier L.space := by
    intro y hy
    have eyl : y ∈ T.parameter '' convexHull ℝ (s : Set (T.index → ℝ × V3)) := by
      rw [hf.image_convexHull hs]
      simpa only [q, Finset.coe_image] using hy
    obtain ⟨x, hx, rfl⟩ := eyl
    rw [hLs, frontier_closedBall']
    exact (T.m9C).2.subset
      (mem_image_of_mem T.parameter ((T.marked 3).convexHull_subset_space hsQ hx))
  obtain ⟨t, ht, hst, htc⟩ := T.gW1 hs
  refine ⟨t, ht, hst, htc, ?_⟩
  intro v hv hsv hvc
  by_contra aZy
  have htL : t.image T.parameter ∈ L.faces :=
    (hf.aNm hi (K.subset_space ht)).mpr ht
  have hvL : v.image T.parameter ∈ L.faces :=
    (hf.aNm hi (K.subset_space hv)).mpr hv
  have m6Q : (t.image T.parameter).card = Module.finrank ℝ V2 + 1 := by
    simpa [htc] using Finset.card_image_iff.mpr (hi.mono (K.subset_space ht))
  have m4b : (v.image T.parameter).card = Module.finrank ℝ V2 + 1 := by
    simpa [hvc] using Finset.card_image_iff.mpr (hi.mono (K.subset_space hv))
  have eS3 : t.image T.parameter ≠ v.image T.parameter := by
    intro he
    have him : T.parameter '' (t : Set (T.index → ℝ × V3)) =
        T.parameter '' (v : Set (T.index → ℝ × V3)) := by
      simpa only [Finset.coe_image] using
        congrArg (fun a : Finset V2 => (a : Set V2)) he
    have htv : t = v := Finset.coe_injective
      ((hi.image_eq_image_iff (K.subset_space ht) (K.subset_space hv)).mp him)
    exact aZy htv.symm
  obtain ⟨y, hy⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (q : Set V2))
    (Finset.coe_nonempty.mpr (L.nonempty_of_mem_faces hq)).convexHull
  have aB5 := L.fte hqc htL hvL m6Q m4b
    (Finset.image_subset_image hst) (Finset.image_subset_image hsv) eS3 hy
  exact (aCe (intrinsicInterior_subset hy)).2 aB5
theorem iWQ
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hscard : s.card = 2) (hsQ : s ∉ (T.marked 3).faces) :
    ∃ t ∈ (T.marked 2).faces, ∃ v ∈ (T.marked 2).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      ∀ u ∈ (T.marked 2).faces, s ⊆ u → u.card = 3 → u = t ∨ u = v := by
  classical
  let K := T.marked 2
  have hf : K.n9 T.parameter :=
    fun t ht => T.bYV t (T.arG 2 ht)
  obtain ⟨hi, himage⟩ := T.i0l
  let L := hf.afc hi
  have hL : L.faces.Finite := hf.apx hi (T.aDd 2)
  have hLs : L.space = D := (hf.akX hi).trans himage
  have hsL : s.image T.parameter ∈ L.faces :=
    (hf.aNm hi (K.subset_space hs)).mpr hs
  have hscL : (s.image T.parameter).card = Module.finrank ℝ V2 := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hscard] using
      (Finset.card_image_iff.mpr (hi.mono (K.subset_space hs)))
  obtain ⟨p, hps, hpQ⟩ := SimplicialComplex.gRA
    (T.arG 3) (T.cWv 3) (T.arG 2 hs) hsQ
  have hpK : p ∈ K.space := K.subset_space hs hps
  have hpD : T.parameter p ∈ D := himage.subset (mem_image_of_mem T.parameter hpK)
  have aMk : T.parameter p ∈ interior D := by
    apply (mem_interior_iff_notMem_frontier hpD).mpr
    rw [frontier_closedBall']
    exact fun h => hpQ ((T.rqh hpK).mp h)
  have hcount := L.coY hL hsL hscL
    ⟨T.parameter p, subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨p, hps, rfl⟩),
      hLs.symm ▸ aMk⟩
  rw [hf.bYK hi hs, K.a7d,
    hscard] at hcount
  obtain ⟨t, v, htv, heq⟩ := ncard_eq_two.mp hcount
  have ht : t ∈ {u : Finset (T.index → ℝ × V3) |
      u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} := heq.symm.subset (Or.inl rfl)
  have hv : v ∈ {u : Finset (T.index → ℝ × V3) |
      u ∈ K.faces ∧ u.card = 3 ∧ s ⊆ u} := heq.symm.subset (Or.inr rfl)
  exact ⟨t, ht.1, v, hv.1, ht.2.2, hv.2.2, ht.2.1, hv.2.1, htv,
    fun u hu hsu huc => heq.subset ⟨hu, huc, hsu⟩⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry
namespace PoincareMT.aY.aoJ
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
  (T : aoJ e R j)
theorem knj
    {s : Finset (T.index → ℝ × V3)} (hsD : s ∈ (T.marked 2).faces)
    (hsB : s ∈ (T.marked 1).faces) (hscard : s.card = 2) :
    ∃ t ∈ (T.marked 1).faces, ∃ v ∈ (T.marked 1).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      ∀ u ∈ (T.marked 1).faces, s ⊆ u → u.card = 3 → u = t ∨ u = v := by
  classical
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hsD
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hsD hps⟩
  have hpB : (T.inverse p : X) ∈ frontier R :=
    (T.c50 (T.ambient.subset_space (T.arG 1 hsB) hps)).mpr
      ((T.marked 1).subset_space hsB hps)
  obtain ⟨f, hf, hi, hint, _⟩ := T.gWY pD hpB
  have hcard : s.card = Module.finrank ℝ P2 := by simpa [Module.finrank_prod] using hscard
  simpa only [Module.finrank_prod, Module.finrank_self] using
    (T.marked 1).iXm (T.aDd 1)
      hsB hcard hps f hf hi hint
open Classical in
theorem rwh
    {s : Finset (T.index → ℝ × V3)} (hsD : s ∈ (T.marked 2).faces)
    (hsB : s ∈ (T.marked 1).faces) (hscard : s.card = 2) :
    let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
    ∃ t ∈ (T.marked 1).faces, ∃ v ∈ (T.marked 1).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      c8 ℝ ((T.marked 1).m6 s).space
        {t.centroid ℝ id, v.centroid ℝ id} ∧
      (((T.marked 1).m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, v.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hsD
  let pD : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hsD hps⟩
  have hpB : (T.inverse p : X) ∈ frontier R :=
    (T.c50 (T.ambient.subset_space (T.arG 1 hsB) hps)).mpr
      ((T.marked 1).subset_space hsB hps)
  obtain ⟨f, hf, hi, _, _⟩ := T.gWY pD hpB
  let S := (T.marked 1).jZ p
  let : Fintype S.faces :=
    (SimplicialComplex.bnr (T.aDd 1) p).fintype
  have hbound : ∀ u ∈ S.faces, u.card ≤ 2 + 1 := by
    intro u hu
    simpa only [Module.finrank_prod, Module.finrank_self] using
      hf.cwR hi hu
  have aEF {u : Finset (T.index → ℝ × V3)}
      (hu : u ∈ (T.marked 1).faces) (hsu : s ⊆ u) : u ∈ S.faces :=
    ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
  have ays : S.m6 s = (T.marked 1).m6 s :=
    (T.marked 1).kmq S
      (fun _ hu => hu.1) s (fun _ hu hsu => aEF hu hsu)
  obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, aJ2⟩ :=
    T.knj hsD hsB hscard
  have hpair := S.dgQ
    hbound (aEF hsB Subset.rfl) (aEF ht hst) (aEF hv hsv)
    hscard htc hvc hst hsv htv (fun u hu hsu huc => aJ2 u hu.1 hsu huc)
  have ace := S.ef6
    hbound (aEF hsB Subset.rfl) (aEF ht hst) (aEF hv hsv)
    hscard htc hvc hst hsv (fun u hu hsu huc => aJ2 u hu.1 hsu huc)
  rw [ays] at hpair ace
  exact ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hpair.1, ace⟩
end PoincareMT.aY.aoJ
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [Qc E] [Qd ℝ E]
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
noncomputable def geK : Set E :=
  ⋃ s : ayD K P D,
    buD K (aGU K P k9 s.val) ((B s).ends 0) ((B s).ends 1)
noncomputable def ekg : Set E :=
  ⋃ s : ayD K P D,
    {aK5 K (aGU K P k9 s.val) ((B s).ends 0),
      aK5 K (aGU K P k9 s.val) ((B s).ends 1)}
theorem acCv
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (s : ayD K P D) {x : E}
    (hx : x ∈ buD K (aGU K P k9 s.val)
      ((B s).ends 0) ((B s).ends 1)) :
    x ∉ K.aaB.aH1 (b3T K P D hD k9) := by
  intro hxD
  have hx0 := ((B s).gZI.symm.subset hx).1
  have hxa := (aQc.kta K P D hD hbound
    k9 s.val s.property (B s) 0).subset ⟨hx0, hxD⟩
  exact Set.disjoint_left.mp ((B s).i3b hbound 0) hx hxa
theorem rC9
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (s : ayD K P D) {x : E}
    (hx : x ∈ buD K (aGU K P k9 s.val)
      ((B s).ends 0) ((B s).ends 1)) :
    bNO K P D hD k9 B h ∩ Prod.fst ⁻¹' {x} =
      {a1b h (s, 0) x, a1b h (s, 1) x} := by
  have hx01 := (B s).gZI.symm.subset hx
  have hxb := rDa K _ (B s).bEn hx
  ext p
  constructor
  · rintro ⟨hp, hpx⟩
    change p ∈ cXf h _ _ Finset.univ at hp
    rcases hp with ⟨y, hy, rfl⟩ | hp
    · have hyx : y = x := hpx
      subst y
      exact (acCv K P D hD k9 B hbound s hx hy).elim
    · obtain ⟨⟨t, i⟩, _, y, hy, rfl⟩ := mem_iUnion₂.mp hp
      have hyx : y = x := hpx
      subst y
      have hst : s = t := by
        by_contra hne
        exact Set.disjoint_left.mp (ng0 K P D k9 hne)
          hxb ((B t).d0O i hy)
      subst t
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (rfl | hp)
    · exact ⟨Or.inr (mem_iUnion₂.mpr ⟨(s, 0), Finset.mem_univ _, x, hx01.1, rfl⟩), rfl⟩
    · have hp' : p = a1b h (s, 1) x := hp
      subst p
      exact ⟨Or.inr (mem_iUnion₂.mpr ⟨(s, 1), Finset.mem_univ _, x, hx01.2, rfl⟩), rfl⟩
theorem rC6
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 → (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    {x : E} (hx : x ∈ Prod.fst '' bNO K P D hD k9 B h)
    (hnot : x ∉ geK K P D k9 B) :
    ∃ p : E × (aDK K P D → ℝ),
      bNO K P D hD k9 B h ∩ Prod.fst ⁻¹' {x} = {p} := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hqx⟩
    have hqp : q.1 = p.1 := (show q.1 = x from hqx).trans hpx.symm
    rcases (rDb K P D hD k9 hbound B h hz hq hp).mp hqp with
      h | ⟨s, y, hy, h | h⟩
    · exact h
    · apply False.elim
      apply hnot
      have hyx : y = x := by simpa only [h.1, a1b] using (show q.1 = x from hqx)
      exact mem_iUnion.mpr ⟨s, hyx ▸ hy⟩
    · apply False.elim
      apply hnot
      have hyx : y = x := by simpa only [h.1, a1b] using (show q.1 = x from hqx)
      exact mem_iUnion.mpr ⟨s, hyx ▸ hy⟩
  · intro hq
    have hq' : q = p := hq
    subst q
    exact ⟨hp, hpx⟩
theorem acCw
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 → (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    (s : ayD K P D) (j : Fin 2) :
    a1b h (s, j) '' buD K (aGU K P k9 s.val)
        ((B s).ends 0) ((B s).ends 1) ⊆ c6c K P D hD k9 B h := by
  apply acCx h (fun i ↦ ((B i.1).disk i.2).1) hz
    (ng3 K P D k9 B)
    Finset.univ (Finset.mem_univ (s, j)) (show _ ⊆ (B s).rim j from subset_union_right)
  intro x hx
  exact (Set.disjoint_left.mp ((B s).i3b hbound j) hx.1 hx.2).elim
theorem ng4
    (hP : P ≤ K.lJ.pZ)
    (s : ayD K P D) :
    buD K (aGU K P k9 s.val)
        ((B s).ends 0) ((B s).ends 1) ∩
        K.aaB.bez (aT4 K P hP) =
      {aK5 K (aGU K P k9 s.val) ((B s).ends 0),
        aK5 K (aGU K P k9 s.val) ((B s).ends 1)} := by
  let e := aGU K P k9 s.val
  have he : ¬ bEb K.lJ.toPreAbstractSimplicialComplex P e :=
    (br2 K.lJ.toPreAbstractSimplicialComplex P
      (dKu K k9) s.val).property
  have hN := ng5 K P hP e he (B s).dIx (B s).bEn
  apply Subset.antisymm
  · rintro x ⟨hx, hr⟩
    exact hN.subset ⟨hr.1, hx⟩
  · intro x hx
    rcases hx with rfl | hx
    · exact ⟨left_mem_segment ℝ _ _,
        ngX K P hP e he ((B s).ends 0) (by
          change (B s).ends 0 ∈ (aGU K P k9 s.val).val
          simp [(B s).bEn])⟩
    · have hx' : x = aK5 K e ((B s).ends 1) := hx
      subst x
      exact ⟨right_mem_segment ℝ _ _,
        ngX K P hP e he ((B s).ends 1) (by
          change (B s).ends 1 ∈ (aGU K P k9 s.val).val
          simp [(B s).bEn])⟩
theorem acCi
    (hP : P ≤ K.lJ.pZ) :
    geK K P D k9 B ∩
      K.aaB.bez (aT4 K P hP) =
        ekg K P D k9 B := by
  ext x
  constructor
  · rintro ⟨hx, hr⟩
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨s,
      (ng4 K P D k9 B hP s).subset ⟨hs, hr⟩⟩
  · intro hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    have hh := (ng4 K P D k9 B hP s).symm.subset hs
    exact ⟨mem_iUnion.mpr ⟨s, hh.1⟩, hh.2⟩
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY
namespace dvf
variable {X : Type*} [Qb X] {R : Set X}
private theorem kq8 {A B T : Set X}
    (hAB : A = B) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (h : ∀ x : B, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hBT) x)) :
    ∀ x : A, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hAT) x) := by
  subst B
  exact h
theorem m71 (C : dvf R) (_hR : IsClosed R)
    (hpi : ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X)),
      ∃ hFT : frontier R ⊆ T, ∀ x : frontier R,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hFT) x)) :
    ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X)), ∀ x : T,
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x) := by
  obtain ⟨hFP, m8b⟩ := hpi R (Or.inl rfl)
  obtain ⟨hFN, dvg⟩ := hpi (interior R)ᶜ (Or.inr rfl)
  have hWP := C.rwd C.efB hFP C.gc3 m8b
  have hWN := C.rwd C.eAW hFN C.kpx dvg
  have hIP : ∀ x : (C.positive ∩ C.negative : Set X),
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_left) x) := by
    exact kq8 C.inter_eq _ _ hWP
  have hIN : ∀ x : (C.positive ∩ C.negative : Set X),
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_right) x) := by
    exact kq8 C.inter_eq _ _ hWN
  have hPA := dh7.ruC
    C.positive C.negative C.dZI C.eDS C.cover hIP hIN
  have hNP : ∀ x : (C.negative ∩ C.positive : Set X),
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_left) x) := by
    exact kq8 (inter_comm _ _) _ _ hIN
  have hNN : ∀ x : (C.negative ∩ C.positive : Set X),
      Function.Injective (FundamentalGroup.map
        (ContinuousMap.inclusion inter_subset_right) x) := by
    exact kq8 (inter_comm _ _) _ _ hIP
  have hNA := dh7.ruC
    C.negative C.positive C.eDS C.dZI
      (by rw [union_comm]; exact C.cover) hNP hNN
  intro T hT x
  rcases hT with rfl | rfl
  · have hSP := C.rwe C.efB hFP C.gc3 x
    intro a b hab
    apply hSP
    apply hPA (ContinuousMap.inclusion C.dDZ x)
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    exact hab
  · have hSN := C.rwe C.eAW hFN C.kpx x
    intro a b hab
    apply hSN
    apply hNA (ContinuousMap.inclusion C.rpd x)
    rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    exact hab
end dvf
theorem j3.rqR
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X (Fin 3 → ℝ)} {R : Set X}
    (he : j3 e R) (hR : Qe R) (aec : Qe (interior R)ᶜ)
    (hne : (interior R).Nonempty) (bzw : (interior (interior R)ᶜ).Nonempty)
    (hpi : ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X)),
      ∃ hFT : frontier R ⊆ T, ∀ x : frontier R,
        Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hFT) x)) :
    ∀ T ∈ ({R, (interior R)ᶜ} : Set (Set X)), ∀ x : T,
      Function.Injective (FundamentalGroup.map (VanKampen.inclusion T) x) := by
  obtain ⟨C⟩ := he.acgH hR aec hne bzw
  exact C.m71 he.closed hpi
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : P2 → ℝ) ⁻¹' ({0} : Set ℝ))
theorem acga {r : ℝ → P2}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c d : ℝ} (hd : d < 32)
    (hreg : ∀ (x : ℝ) (j : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (j : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (j : ℝ)) = m * (y - x))
    (k : ℤ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {u v : P2} (huv : u.1 < v.1) {B : Set P2}
    (aqI : ({u, v} : Set P2) = {aEi r (c + 32 * (k : ℝ)) a,
      aEi r (c + 32 * (k : ℝ)) b})
    (hball : c8 P2 B
      ((aEi r (c + 32 * (k : ℝ)) '' Icc a b) ∪ segment ℝ u v))
    (sW : B ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d)
    (cpN : B ∩ Z = segment ℝ u v)
    (oL : B ∩ (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) =
      aEi r (c + 32 * (k : ℝ)) '' Icc a b)
    (hbase : (⋃ j : ℤ, aEi r (c + 32 * (j : ℝ)) '' Icc (0 : ℝ) 1) ∩
      segment ℝ u v = {u, v}) :
    ∃ (ε : ℝ) (D : Set P2) (H : I → P2 ≃ₜ P2) (F Fi : (ℝ × P2) → P2),
      0 < ε ∧ d + 2 * ε < 32 ∧
      c8 P2 D (frontier D) ∧
      D ⊆ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε) ∧
      H 0 = Homeomorph.refl P2 ∧
      Qf (fun z : I × P2 => H z.1 z.2) ∧
      Qf (fun z : I × P2 => (H z.1).symm z.2) ∧
      (∀ t : I, ∀ x : P2, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ (j : ℤ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        aEi r (c + 32 * (j : ℝ)) s ∉
          aEi r (c + 32 * (k : ℝ)) '' Ioo a b →
        H t (aEi r (c + 32 * (j : ℝ)) s) =
          aEi r (c + 32 * (j : ℝ)) s) ∧
      H 1 '' (aEi r (c + 32 * (k : ℝ)) '' Icc a b) = segment ℝ u v ∧
      (∀ t : I, ∀ x : P2, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : P2, Fi ((t : ℝ), x) = (H t).symm x) ∧
      ∀ K : SimplicialComplex ℝ P2, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  let Q (j : ℤ) := aEi r (c + 32 * (j : ℝ))
  let W := Q k '' Icc a b
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hW : c8 ℝ W {u, v} := by
    rw [aqI]
    simpa only [image_pair] using (aa2 hab).aqT
      (ncY hr _) hsub (ncX hi _)
  have m00 : W ⊆ ⋃ j : ℤ, Q j '' Icc (0 : ℝ) 1 :=
    fun _ hx => mem_iUnion.mpr ⟨k, image_mono hsub hx⟩
  have df6 : W ∩ Z = {u, v} := by
    apply Subset.antisymm
    · intro x hx
      exact hbase.subset ⟨m00 hx.1, cpN.subset ⟨hball.1 (Or.inl hx.1), hx.2⟩⟩
    · intro x hx
      exact ⟨hW.1 hx, (cpN.symm.subset (hbase.symm.subset hx).2).2⟩
  have hu0 : u.2 = 0 := (df6.symm.subset (by simp)).2
  have hv0 : v.2 = 0 := (df6.symm.subset (by simp)).2
  obtain ⟨ε, l, s, T, E, hε, oT, hBU, _, _, _, _, hT, _, jG, mJ,
    _, hE, hBE, _, _, hcover⟩ := rvT hr hi aXZ hd hreg k
      ha hab hb aqI hball sW cpN oL hbase
  have aEv : ∀ x ∈ T.space, x.2 = 0 → x = u ∨ x = v := by
    intro x hx hz
    exact aqI.symm.subset (mJ x hx hz)
  obtain ⟨D, H, F, Fi, hD, hDU, hzero, hc, hci, hfix, hres, yP,
    hF, hFi, hPL⟩ := ru4 hW huv hu0 hv0
      (fun x hx => (sW (hball.1 (Or.inl hx))).2.1) df6
      (by simpa only [union_comm] using hball) (isOpen_Ioo.prod isOpen_Ioo)
      hBU hE.isClosed hBE T hT jG aEv
  refine ⟨ε, D, H, F, Fi, hε, oT, hD, hDU, hzero, hc, hci, hfix,
    ?_, yP, hF, hFi, hPL⟩
  intro t j s hs hout
  by_cases hin : Q j s ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-ε) (d + ε)
  · exact hres t _ (hcover ⟨⟨mem_iUnion.mpr ⟨j, mem_image_of_mem (Q j) hs⟩, hin⟩, hout⟩)
  · exact hfix t _ (fun h => hin (hDU (interior_subset h)))
end PoincareMT.aY.dO
end
section
open Set Metric
open scoped OnePoint
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
local notation "X3" => OnePoint V3
theorem absi {S : Set V3} (hS : bh0 S) :
    ∃ D : Set V3, Qe D ∧ frontier D = S ∧ S ⊆ D ∧
      ∃ U V : Set X3, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
        U ∪ V = (((↑) : V3 → X3) '' S)ᶜ ∧
        U ⊆ ((↑) : V3 → X3) '' D ∧ V = (((↑) : V3 → X3) '' D)ᶜ ∧
        ∃ q : C(X3, X3), Function.Surjective q ∧
          (∀ x y, q x = q y ↔ x = y ∨
            (q x = ((0 : V3) : X3) ∧ q y = ((0 : V3) : X3)) ∨
            (q x = ∞ ∧ q y = ∞)) ∧
          q ⁻¹' {((0 : V3) : X3)} ⊆ U ∧ q ⁻¹' {∞} ⊆ V ∧
          (∀ x, q x ∈ ((↑) : V3 → X3) '' sphere (0 : V3) 1 ↔
            x ∈ ((↑) : V3 → X3) '' S) ∧
          (∀ x, q x ∈ ((↑) : V3 → X3) '' closedBall (0 : V3) 1 ↔
            x ∈ ((↑) : V3 → X3) '' D) ∧
          ∃ p : X3, p ∈ ((↑) : V3 → X3) '' S ∧
            q p ≠ ((0 : V3) : X3) ∧ q p ≠ ∞ := by
  obtain ⟨D, hD, cW, hSD, U, V, hU, hV, hUV, hunion, hUD, hVD,
    e, hes, hbase, hneg, hpos, ju⟩ := hS.abrb
  have hT : (sphere (0 : V3) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  let : Nonempty (sphere (0 : V3) 1) := hT.to_subtype
  have gV8 : U ∪ V = (cxa.c5I e)ᶜ := by
    rw [hbase]
    exact hunion
  obtain ⟨A, B, hA, hB, hAB, hAU, hBV, _, _, hcover, bVa, dZK⟩ :=
    cxa.abrz e hes hU hV hUV gV8 hneg hpos
  obtain ⟨q, hq, hqA, hqB, hqC⟩ :=
    cxa.absj e hes hA hB hAB hcover bVa dZK
  obtain ⟨hzero, hinfty, abD⟩ :=
    cxa.absk e hes hcover bVa dZK q hqA hqB hqC
  have hBD : B ⊆ (((↑) : V3 → X3) '' D)ᶜ := by
    rw [← hVD]
    exact hBV
  obtain ⟨hmark, hball⟩ := cxa.absl e hes
    hcover bVa dZK (hAU.trans hUD) hBD ju q hqA hqB hqC
  have c7g (x : X3) : q x ∈ ((↑) : V3 → X3) '' sphere (0 : V3) 1 ↔
      x ∈ ((↑) : V3 → X3) '' S := by
    simpa only [hbase] using hmark x
  refine ⟨D, hD, cW, hSD, U, V, hU, hV, hUV, hunion, hUD, hVD,
    q, hq, ?_, ?_, ?_, c7g, hball, ?_⟩
  · intro x y
    rw [hzero x, hzero y, hinfty x, hinfty y]
    exact abD x y
  · intro x hx
    exact hAU ((hzero x).mp hx)
  · intro x hx
    exact hBV ((hinfty x).mp hx)
  · obtain ⟨u, hu⟩ := hT
    let s : S := hS.parametrization ⟨u, hu⟩
    let p : X3 := (s : V3)
    have hp : p ∈ ((↑) : V3 → X3) '' S := ⟨s, s.property, rfl⟩
    have hqp := (c7g p).mpr hp
    refine ⟨p, hp, ?_, ?_⟩
    · intro heq
      rw [heq, OnePoint.coe_injective.mem_set_image, mem_sphere_zero_iff_norm,
        norm_zero] at hqp
      exact zero_ne_one hqp
    · intro heq
      rw [heq] at hqp
      exact OnePoint.infty_notMem_image_coe hqp
end PoincareMT.aY.bh0
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable (ι κ : Type*) [Fintype ι] [Fintype κ]
  (L : Submodule ℤ (κ → ℝ)) [Qi L]
  {α : Type*}
  {d : α → Qa (lY ι κ L) (Fin 3 → ℝ)}
  {S : Set (lY ι κ L)}
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ L
local notation "pi" => (fun x : V =>
  (Prod.fst x, (QuotientAddGroup.mk (Prod.snd x) : (κ → ℝ) ⧸ L.toAddSubgroup)))
theorem oG.abOK
    (s : oG d S) (hd : aex ι κ L d)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (hSR : S ⊆ p7 ι κ L) :
    ∃ B T : Set V,
      c8 ((ℝ × ℝ) × ℝ) B T ∧ InjOn pi B ∧
      pi '' T = S ∧ B ⊆ closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) := by
  classical
  obtain ⟨T, l, hl, hquot⟩ := s.abO5 hd
  let qT : T ≃ₜ S := l.symm.trans s.parametrization
  have hpi (x : T) : pi x = (qT x : W) := by
    change pi x = (s.parametrization (l.symm x) : W)
    simpa only [l.apply_symm_apply] using hquot (l.symm x)
  have bL2 : pi '' T = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hpi ⟨y, hy⟩]
      exact (qT ⟨y, hy⟩).property
    · intro hx
      refine ⟨qT.symm ⟨x, hx⟩, (qT.symm ⟨x, hx⟩).property, ?_⟩
      rw [hpi]
      exact congrArg Subtype.val (qT.apply_symm_apply ⟨x, hx⟩)
  have hpT : InjOn pi T := by
    intro x hx y hy hxy
    have heq : qT ⟨x, hx⟩ = qT ⟨y, hy⟩ :=
      Subtype.ext ((hpi ⟨x, hx⟩).symm.trans (hxy.trans (hpi ⟨y, hy⟩)))
    exact congrArg Subtype.val (qT.injective heq)
  let : CompactSpace (sphere (0 : Fin 3 → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace T := l.compactSpace
  have hT : Qe T := isCompact_iff_compactSpace.mpr inferInstance
  let e := l.symm.trans (Homeomorph.setCongr
    (frontier_closedBall (0 : Fin 3 → ℝ) one_ne_zero).symm)
  have he : e.f8 := hl.symm.setCongr rfl
    (frontier_closedBall (0 : Fin 3 → ℝ) one_ne_zero).symm
  have hTc : IsConnected T := e.eBv
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp)
  obtain ⟨J, hJ, bze, hTJ⟩ := hT.bYC
  have bWx : (interior J.space).Nonempty := hTc.nonempty.mono hTJ
  have e0l : Module.finrank ℝ V = 3 := by simpa [Module.finrank_prod] using hdim
  obtain ⟨U, hU, hUc, hUf, _, hB, _⟩ := he.egB
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    (by simp) e0l (J.adC hJ) bze bWx hTJ J hJ rfl
  have hUb : Bornology.IsBounded U := hB.isCompact.isBounded.subset subset_closure
  let p : V →+ W := (AddMonoidHom.id (ι → ℝ)).prodMap
    (QuotientAddGroup.mk' L.toAddSubgroup)
  have bMK : InjOn pi (closure U) :=
    kcE p hU hUb hUc
      (hUf.symm ▸ hTc) (hUf.symm ▸ hpT)
  refine ⟨closure U, T, hB, bMK, bL2, ?_⟩
  have dlR (y : V) (hy : y ∈ frontier U) (i : ι) : |y.1 i| ≤ 1 := by
    have hyS : pi y ∈ S := bL2 ▸ mem_image_of_mem pi (hUf ▸ hy)
    have hyR := hSR hyS
    have hnorm : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp hyR.1
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y.1 i).trans hnorm
  intro x hx
  refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  let A : V →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp (LinearMap.fst ℝ (ι → ℝ) (κ → ℝ))).toAffineMap
  have hv : 0 < A.linear (Pi.single i 1, 0) := by simp [A]
  have j4 : x.1 i ≤ 1 := hU.dHS hUb A _ hv
    (fun y hy => (abs_le.mp (dlR y hy i)).2) x hx
  have hnv : 0 < (-A).linear (-(Pi.single i 1, 0)) := by
    change 0 < -(A.linear (-((Pi.single i 1, 0) : V)))
    rw [map_neg, neg_neg]
    exact hv
  have hneg := hU.dHS hUb (-A) _ hnv
    (a := 1) (fun y hy => by
      change -y.1 i ≤ 1
      linarith [(abs_le.mp (dlR y hy i)).1]) x hx
  change -x.1 i ≤ 1 at hneg
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, j4⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => (ℝ × V2)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "Q" => sphere (0 : V2) 1
local notation "Param" => Set.prod (Icc (-1 : ℝ) 1) Q
theorem abGS
    (abGT : khK)
    (A : W ≃ₜ W) (hAL : A '' aoP = aoP)
    (hAf : EqOn A id (frontier aoP)) {B T : Set W}
    (hB : c8 W B (T ∪ aV2))
    (hBL : B ⊆ aoP) (hT : IsClosed T)
    (kS : B ∩ frontier aoP = aV2)
    (apy : T ∩ frontier aoP = bc7)
    (tau : aNn ≃ₜ T) (kB : tau.f8)
    (hfix : ∀ x : aNn, (x : W) ∈ bc7 → (tau x : W) = x)
    (unit : Param ≃ₜ T) (gW4 : unit.f8)
    (hunit : ∀ x : Param, ∀ hx : cp0 x ∈ aNn,
      (tau ⟨cp0 x, hx⟩ : W) = unit x)
    (hKB : A '' bVd ⊆ B) (hKT : Disjoint (A '' bVd) T) :
    ∃ (marked : aNn ≃ₜ T)
      (e : frontier atW ≃ₜ frontier (aCJ B))
      (D : Set W) (b : closedBall (0 : V2) 1 ≃ₜ D),
      marked.f8 ∧
      (∀ x : aNn, (x : W) ∈ bc7 → (marked x : W) = x) ∧
      e.f8 ∧
      (∀ (x : aNn) (hx : (x : W) ∈ frontier atW),
        (e ⟨x, hx⟩ : W) = marked x) ∧
      (∀ (x : cE4) (hx : (x : W) ∈ frontier atW),
        (e ⟨x, hx⟩ : W) = x) ∧
      Qe D ∧ D ⊆ aCJ B ∧ b.f8 ∧
      (∀ x : Q, bVe x ∈ frontier atW) ∧
      (∀ (x : Q) (hx : bVe x ∈ frontier atW),
        (b ⟨x, sphere_subset_closedBall x.property⟩ : W) =
          e ⟨bVe x, hx⟩) ∧
      ∀ x : closedBall (0 : V2) 1,
        (b x : W) ∈ frontier (aCJ B) ↔ (x : V2) ∈ Q := by
  obtain ⟨marked, e, S, gamma, F, hm, fxC, he, fe7, gW5,
    kN, hS, aPF, hmarked, hF⟩ :=
    abGU A hAL hAf hB hBL hT kS apy
      tau kB hfix unit gW4 hunit hKB hKT
  let l : W ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  let a := l.toContinuousAffineEquiv
  let E : Set W := aCJ B
  obtain ⟨eqQ, abGV⟩ := riT a
    hB.isCompact.isClosed (hB.bJ9 rfl) hBL hT
    (hB.aGR rfl) kS apy tau kB hfix
  have exQ : a '' frontier E = frontier (a '' E) :=
    a.toHomeomorph.image_frontier E
  have hSa : a '' S ⊆ frontier (a '' E) := by
    have h := image_mono (f := a) hS
    rwa [exQ] at h
  let m4e : Q ≃ₜ (a '' S) := gamma.trans (a.toHomeomorph.image S)
  have mgx : m4e.f8 := by
    obtain ⟨g, hg, hgeq⟩ := kN
    exact ⟨fun x => a (g x), hg.postcomp a.toContinuousAffineMap,
      fun x => congrArg a (hgeq x)⟩
  let FA : C(closedBall (0 : V2) 1, a '' E) :=
    ⟨fun x => ⟨a (F x), ⟨F x, (F x).property, rfl⟩⟩,
      (a.continuous.comp (continuous_subtype_val.comp F.continuous)).subtype_mk _⟩
  have hFA (x : Q) : (FA ⟨x, sphere_subset_closedBall x.property⟩ : V3) = m4e x :=
    congrArg a (hF x)
  obtain ⟨DA, bA, hDA, hDAE, hbA, abGX, abGY⟩ :=
    abGT (a '' E) eqQ abGV (a '' S) hSa m4e mgx FA hFA
  let D : Set W := a.symm '' DA
  let b : closedBall (0 : V2) 1 ≃ₜ D := bA.trans (a.symm.toHomeomorph.image DA)
  have hD : Qe D := hDA.image a.symm.continuous
  have hDE : D ⊆ E := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hDAE hz
    rw [← hyz, a.symm_apply_apply]
    exact hy
  have hb : b.f8 := by
    obtain ⟨g, hg, hgeq⟩ := hbA
    exact ⟨fun x => a.symm (g x), hg.postcomp a.symm.toContinuousAffineMap,
      fun x => congrArg a.symm (hgeq x)⟩
  have fq (x : Q) : (b ⟨x, sphere_subset_closedBall x.property⟩ : W) = gamma x := by
    have h := abGX x
    change (bA ⟨x, sphere_subset_closedBall x.property⟩ : V3) = a (gamma x : W) at h
    change a.symm (bA ⟨x, sphere_subset_closedBall x.property⟩ : V3) = _
    rw [h, a.symm_apply_apply]
  have kZ (x : closedBall (0 : V2) 1) :
      (b x : W) ∈ frontier E ↔ (x : V2) ∈ Q := by
    have hmem : (b x : W) ∈ frontier E ↔ (bA x : V3) ∈ frontier (a '' E) := by
      rw [← exQ]
      constructor
      · intro hx
        exact ⟨a.symm (bA x : V3), hx, a.apply_symm_apply _⟩
      · rintro ⟨y, hy, hyx⟩
        change a.symm (bA x : V3) ∈ frontier E
        rw [← hyx, a.symm_apply_apply]
        exact hy
    exact hmem.trans (abGY x)
  exact ⟨marked, e, D, b, hm, fxC, he, fe7, gW5, hD, hDE, hb, aPF,
    fun x hx => (fq x).trans (hmarked x hx), kZ⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
theorem abLj
    {X E ι : Type*} [Qb X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (c : ι → Qa X E)
    (hcover : ∀ x : X, ∃ i, x ∈ (c i).source)
    (p : Qa (Fin 3 → ℝ) X) (d : Qa X E)
    (abp : ∀ i, k7 (p.trans (c i)) (p.trans (c i)).source)
    {U : Set X} (hU : IsOpen U)
    (fxI : ∀ i, k7 (d ∘ (c i).symm)
      ((c i).target ∩ (c i).symm ⁻¹' U)) :
    k7 (p.trans d) (p.source ∩ p ⁻¹' U) := by
  have hN : IsOpen (p.source ∩ p ⁻¹' U) := p.isOpen_inter_preimage hU
  apply k7.locality
  intro x hx
  obtain ⟨i, hi⟩ := hcover (p x)
  let T := p.trans (c i)
  have hsub : (p.source ∩ p ⁻¹' U) ∩ T.source ⊆
      T.source ∩ T ⁻¹' ((c i).target ∩ (c i).symm ⁻¹' U) := by
    intro y hy
    refine ⟨hy.2, (c i).mapsTo hy.2.2, ?_⟩
    change (c i).symm ((c i) (p y)) ∈ U
    have hcy : p y ∈ (c i).source := hy.2.2
    rw [(c i).left_inv hcy]
    exact hy.1.2
  refine ⟨T.source, ⟨hx.1, hi⟩, ?_⟩
  apply (((fxI i).comp (abp i)).mono (hN.inter T.open_source) hsub).congr
  intro y hy
  change d ((c i).symm ((c i) (p y))) = d (p y)
  have hcy : p y ∈ (c i).source := hy.2.2
  rw [(c i).left_inv hcy]
theorem abLk
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (c : ι → Qa X E)
    (J : Finset (Fin 3)) (e4w : bwH E J)
    (p : Qa (Fin 3 → ℝ) X) (d : Qa X E)
    (hp : ap1 J ⊆ p.source) (hpd : p.target ⊆ d.source)
    (abp : ∀ i, k7 ((c i).symm.trans p.symm)
      ((c i).symm.trans p.symm).source)
    {U : Set X} (hU : IsOpen U)
    (fxI : ∀ i, k7 (d ∘ (c i).symm)
      ((c i).target ∩ (c i).symm ⁻¹' U))
    {N : Set (Fin 3 → ℝ)} (hN : IsOpen N)
    (cW : frontier (ap1 J) ⊆ N)
    (m5A : k7 (p.trans d) ((p.trans d).source ∩ N)) :
    ∃ (F : X ≃ₜ X) (V S : Set X),
      IsOpen V ∧ Qe S ∧ S ⊆ p.target ∧ EqOn F id Sᶜ ∧
      S = p '' (ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2) ∧
      V = (U \ S) ∪ p '' (ball (0 : Fin 3 → ℝ) 1 ∪
        (((p.trans d).source ∩ N) ∩ e4x J)) ∧
      ∀ i, k7 ((d ∘ F) ∘ (c i).symm)
        ((c i).target ∩ (c i).symm ⁻¹' V) := by
  obtain ⟨F, hS, hSp, ayo, lP, ad6⟩ :=
    abLl J e4w p d hp hpd hN cW m5A
  let S := p '' (ap1 J ∩ closedBall (0 : Fin 3 → ℝ) 2)
  let W := ball (0 : Fin 3 → ℝ) 1 ∪
    (((p.trans d).source ∩ N) ∩ e4x J)
  have hW : IsOpen W := isOpen_ball.union
    (((p.trans d).open_source.inter hN).inter (rkB J))
  have hWp : W ⊆ p.source := by
    rintro x (hx | hx)
    · apply hp
      intro i _
      have hnorm : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
      have hi := (pi_norm_le_iff_of_nonneg zero_le_one).mp hnorm i
      simpa only [Real.norm_eq_abs] using hi
    · exact hx.1.1.1
  have abLm : k7 (d ∘ F ∘ p) (ball (0 : Fin 3 → ℝ) 1) := by
    apply lP.c4Q isOpen_ball
    rw [interior_closedBall _ one_ne_zero]
  have hWpl : k7 (d ∘ F ∘ p) W := by
    apply k7.locality
    rintro x (hx | hx)
    · exact ⟨ball 0 1, hx, abLm.mono (hW.inter isOpen_ball) inter_subset_right⟩
    · exact ⟨_, hx, ad6.mono (hW.inter ad6.isOpen) inter_subset_right⟩
  have aFd : IsOpen (U \ S) := hU.inter hS.isClosed.isOpen_compl
  have hNew : IsOpen (p '' W) := p.isOpen_image_of_subset_source hW hWp
  let V := (U \ S) ∪ p '' W
  have hV : IsOpen V := aFd.union hNew
  refine ⟨F, V, S, hV, hS, hSp, ayo, rfl, rfl, ?_⟩
  intro i
  let T := (c i).symm.trans p.symm
  let m5B := (c i).target ∩ (c i).symm ⁻¹' (U \ S)
  let knX := (c i).target ∩ (c i).symm ⁻¹' (p '' W)
  let Y := (c i).target ∩ (c i).symm ⁻¹' V
  have rkC : IsOpen m5B := (c i).isOpen_inter_preimage_symm aFd
  have rkD : IsOpen knX := (c i).isOpen_inter_preimage_symm hNew
  have hY : IsOpen Y := (c i).isOpen_inter_preimage_symm hV
  have iQN : k7 ((d ∘ F) ∘ (c i).symm) m5B := by
    apply ((fxI i).mono rkC (fun _ hx => ⟨hx.1, hx.2.1⟩)).congr
    intro x hx
    change d ((c i).symm x) = d (F ((c i).symm x))
    exact congrArg d (ayo hx.2.2).symm
  have knY : knX ⊆ T.source ∩ T ⁻¹' W := by
    rintro x ⟨hx, y, hy, heq⟩
    have hxy : (c i).symm x ∈ p.target := heq ▸ p.mapsTo (hWp hy)
    refine ⟨⟨hx, hxy⟩, ?_⟩
    change p.symm ((c i).symm x) ∈ W
    rw [← heq, p.left_inv (hWp hy)]
    exact hy
  have bwL : k7 ((d ∘ F) ∘ (c i).symm) knX := by
    apply ((hWpl.comp (abp i)).mono rkD knY).congr
    intro x hx
    change d (F (p (p.symm ((c i).symm x)))) = d (F ((c i).symm x))
    have gvP : (c i).symm x ∈ p.target := (knY hx).1.2
    rw [p.right_inv gvP]
  apply k7.locality
  intro x hx
  rcases hx.2 with ajL | aUm
  · exact ⟨m5B, ⟨hx.1, ajL⟩, iQN.mono (hY.inter rkC) inter_subset_right⟩
  · exact ⟨knX, ⟨hx.1, aUm⟩, bwL.mono (hY.inter rkD) inter_subset_right⟩
end PoincareMT.aY
end
section
open Set Metric Geometry aoI
namespace PoincareMT.aY
private theorem rk1
    {ι : Type*} [Fintype ι] (hdim : Fintype.card ι = 3)
    {a b : ι → ℝ} {d o q : Set (ι → ℝ)}
    (hd : c8 (ℝ × ℝ) d q)
    (ho : c8 (ℝ × ℝ) o q)
    (hdo : d ∩ o = q) (agg : d ∪ o ⊆ Icc a b) :
    ∃ C : Set (ι → ℝ), c8 ((ℝ × ℝ) × ℝ) C (d ∪ o) ∧
      C ⊆ Icc a b := by
  classical
  obtain ⟨e, he, _, _⟩ := hd.ehc ho hdo
  obtain ⟨K, hK, hcv, hSK⟩ :=
    (hd.isCompact.union ho.isCompact).bYC
  have hne : (interior K.space).Nonempty := by
    obtain ⟨x, hx, _⟩ := hd.sdiff_nonempty
    exact ⟨x, hSK (Or.inl hx)⟩
  have kF : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  obtain ⟨U, hU, _, hUf, _, hUB, _⟩ := he.egB
    (cMf (Or.inl rfl)) kF (c43 (Or.inl rfl))
    (by simp [Module.finrank_prod]) (by simpa using hdim)
    (K.adC hK) hcv hne hSK K hK rfl
  refine ⟨closure U, hUB, ?_⟩
  have hUb : Bornology.IsBounded U := hUB.isCompact.isBounded.subset subset_closure
  intro x hx
  constructor
  · intro i
    let A : (ι → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i).toAffineMap
    have hv : 0 < (-A).linear (-(Pi.single i 1)) := by simp [A]
    have hle := hU.dHS hUb (-A) _ hv
      (a := -a i) (fun y hy => by
        change -y i ≤ -a i
        exact neg_le_neg ((agg (hUf ▸ hy)).1 i)) x hx
    change -x i ≤ -a i at hle
    linarith
  · intro i
    let A : (ι → ℝ) →ᵃ[ℝ] ℝ := (LinearMap.proj i).toAffineMap
    have hv : 0 < A.linear (Pi.single i 1) := by simp [A]
    exact hU.dHS hUb A _ hv
      (a := b i) (fun y hy => (agg (hUf ▸ hy)).2 i) x hx
private theorem rk2
    {E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    {W C S T D L : Set E}
    (hW : c8 ((ℝ × ℝ) × ℝ) W S)
    (hC : c8 ((ℝ × ℝ) × ℝ) C T)
    (hWL : W ⊆ L) (hCL : C ⊆ L)
    (hT : T ⊆ S ∪ frontier L) (hST : S ∩ T = D)
    (daZ : ((W ∩ frontier L) \ T).Nonempty) : W ∩ C = D := by
  have hd : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have kO : Disjoint (frontier (interior C)) (interior W) := by
    rw [hC.dYC hd]
    apply Set.disjoint_left.mpr
    intro x hxT hxW
    rcases hT hxT with hxS | hxL
    · have hxF : x ∈ frontier W := (hW.aGR hd).symm ▸ hxS
      exact hxF.2 hxW
    · exact hxL.2 (interior_mono hWL hxW)
  have hdis : Disjoint (interior W) (interior C) := by
    apply Set.disjoint_left.mpr
    intro x hxW hxC
    have hsub := (hW.dIt hd).isPreconnected
      |>.aTT isOpen_interior kO ⟨x, hxW, hxC⟩
    have hWC : W ⊆ C := by
      rw [← hW.bJ9 hd,
        ← hC.bJ9 hd]
      exact closure_mono hsub
    obtain ⟨y, ⟨hyW, hyL⟩, hyT⟩ := daZ
    apply hyT
    rw [← hC.aGR hd]
    exact ⟨subset_closure (hWC hyW), fun hy => hyL.2 (interior_mono hCL hy)⟩
  have heq := kcD
    isOpen_interior isOpen_interior hdis
  rwa [hW.bJ9 hd, hC.bJ9 hd,
    hW.dYC hd, hC.dYC hd,
    hST] at heq
private theorem abMK
    {E : Type*} [Qc E] [Qd ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    {K L : Set E}
    (hK : c8 ((ℝ × ℝ) × ℝ) K (frontier L))
    (hL : c8 ((ℝ × ℝ) × ℝ) L (frontier L))
    (hKL : K ⊆ L) : K = L := by
  have hd : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  apply Subset.antisymm hKL
  have kO : Disjoint (frontier (interior K)) (interior L) := by
    rw [hK.dYC hd]
    exact Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy)
  obtain ⟨x, hx⟩ := (hK.dIt hd).nonempty
  have hsub := (hL.dIt hd).isPreconnected
    |>.aTT isOpen_interior kO
      ⟨x, interior_mono hKL hx, hx⟩
  rw [← hL.bJ9 hd, ← hK.bJ9 hd]
  exact closure_mono hsub
private theorem kn7
    {X : Type*} {b d q : Set X} (hbd : b ∩ d = q) :
    (b ∪ d) \ (d \ q) = b := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    rcases hx with hxb | hxd
    · exact hxb
    · have hxq : x ∈ q := by
        by_contra h
        exact hn ⟨hxd, h⟩
      exact (hbd.symm.subset hxq).1
  · intro hxb
    exact ⟨Or.inl hxb, fun hx => hx.2 (hbd.subset ⟨hxb, hx.1⟩)⟩
theorem abML
    {ι : Type*} [Fintype ι] (hdim : Fintype.card ι = 3)
    {a b : ι → ℝ} {B sigma d₀ d₁ o₀ o₁ q₀ q₁ : Set (ι → ℝ)}
    (hL : c8 ((ℝ × ℝ) × ℝ) (Icc a b) (frontier (Icc a b)))
    (hB : c8 ((ℝ × ℝ) × ℝ) B ((sigma ∪ d₀) ∪ d₁))
    (hBL : B ⊆ Icc a b)
    (hd₀ : c8 (ℝ × ℝ) d₀ q₀)
    (hd₁ : c8 (ℝ × ℝ) d₁ q₁)
    (ho₀ : c8 (ℝ × ℝ) o₀ q₀)
    (ho₁ : c8 (ℝ × ℝ) o₁ q₁)
    (m54 : d₀ ∩ o₀ = q₀) (m55 : d₁ ∩ o₁ = q₁)
    (rk3 : d₀ ∩ sigma = q₀) (rk4 : d₁ ∩ sigma = q₁)
    (hdd : Disjoint d₀ d₁) (hoo : Disjoint o₀ o₁)
    (kn8 : ((sigma ∪ d₀) ∪ d₁) ∩ o₀ = q₀)
    (rk5 : ((sigma ∪ d₀) ∪ d₁) ∩ o₁ = q₁)
    (cW : frontier (Icc a b) = (sigma ∪ o₀) ∪ o₁)
    (hq₁ : q₁.Nonempty) :
    ∃ C₀ C₁ : Set (ι → ℝ),
      c8 ((ℝ × ℝ) × ℝ) C₀ (d₀ ∪ o₀) ∧
      c8 ((ℝ × ℝ) × ℝ) C₁ (d₁ ∪ o₁) ∧
      C₀ ⊆ Icc a b ∧ C₁ ⊆ Icc a b ∧ B ∩ C₀ = d₀ ∧
      (B ∪ C₀) ∩ C₁ = d₁ ∧ (B ∪ C₀) ∪ C₁ = Icc a b := by
  have e0l : Module.finrank ℝ (ι → ℝ) = 3 := by simpa using hdim
  have hqS₀ : q₀ ⊆ sigma := fun _ hx => (rk3.symm.subset hx).2
  have kn9 : q₁ ⊆ sigma := fun _ hx => (rk4.symm.subset hx).2
  have m56 : o₀ ⊆ frontier (Icc a b) := fun _ hx => cW.symm ▸ Or.inl (Or.inr hx)
  have rk6 : o₁ ⊆ frontier (Icc a b) := fun _ hx => cW.symm ▸ Or.inr hx
  have abMN : sigma ⊆ frontier (Icc a b) :=
    fun _ hx => cW.symm ▸ Or.inl (Or.inl hx)
  have hdB₀ : d₀ ⊆ B := fun _ hx => hB.1 (Or.inl (Or.inr hx))
  have hdB₁ : d₁ ⊆ B := fun _ hx => hB.1 (Or.inr hx)
  obtain ⟨C₀, hC₀, koa⟩ := rk1 hdim hd₀ ho₀ m54
    (union_subset (hdB₀.trans hBL) (m56.trans isClosed_Icc.frontier_subset))
  obtain ⟨C₁, hC₁, kob⟩ := rk1 hdim hd₁ ho₁ m55
    (union_subset (hdB₁.trans hBL) (rk6.trans isClosed_Icc.frontier_subset))
  have aWG : B ∩ C₀ = d₀ := by
    apply rk2 e0l hB hC₀ hBL koa
    · exact fun _ hx => hx.elim (fun h => Or.inl (Or.inl (Or.inr h)))
        (fun h => Or.inr (m56 h))
    · ext x
      constructor
      · rintro ⟨hxS, hxd | hxo⟩
        · exact hxd
        · exact hd₀.1 (kn8.subset ⟨hxS, hxo⟩)
      · intro hxd
        exact ⟨Or.inl (Or.inr hxd), Or.inl hxd⟩
    · obtain ⟨y, hy⟩ := hq₁
      refine ⟨y, ⟨hB.1 (Or.inl (Or.inl (kn9 hy))), abMN (kn9 hy)⟩, ?_⟩
      rintro (hyd | hyo)
      · exact Set.disjoint_left.mp hdd hyd (hd₁.1 hy)
      · exact Set.disjoint_left.mp hoo hyo (ho₁.1 hy)
  have abMQ : (((sigma ∪ d₀) ∪ d₁) \ d₀).Nonempty := by
    obtain ⟨x, hx, _⟩ := hd₁.sdiff_nonempty
    exact ⟨x, Or.inr hx, fun h => Set.disjoint_left.mp hdd h hx⟩
  have abMR : ((d₀ ∪ o₀) \ d₀).Nonempty := by
    obtain ⟨x, hx, hxq⟩ := ho₀.sdiff_nonempty
    exact ⟨x, Or.inr hx, fun hd => hxq (m54.subset ⟨hd, hx⟩)⟩
  have fut := hB.f7j hC₀ hd₀
    (fun _ hx => Or.inl (Or.inr hx)) subset_union_left abMQ abMR aWG
  have hW : c8 ((ℝ × ℝ) × ℝ) (B ∪ C₀) ((sigma ∪ o₀) ∪ d₁) := by
    have hrest : (sigma ∪ d₁) ∩ d₀ = q₀ := by
      ext x
      constructor
      · rintro ⟨hx | hx, hxd⟩
        · exact rk3.subset ⟨hxd, hx⟩
        · exact (Set.disjoint_left.mp hdd hxd hx).elim
      · intro hx
        exact ⟨Or.inl (hqS₀ hx), hd₀.1 hx⟩
    have hremove : ((sigma ∪ d₀) ∪ d₁) \ (d₀ \ q₀) = sigma ∪ d₁ := by
      rw [union_right_comm sigma d₀ d₁]
      exact kn7 hrest
    have hcap : (d₀ ∪ o₀) \ (d₀ \ q₀) = o₀ := by
      rw [union_comm d₀ o₀]
      exact kn7 ((inter_comm o₀ d₀).trans m54)
    rw [hremove, hcap, union_right_comm sigma d₁ o₀] at fut
    exact fut
  have hWL : B ∪ C₀ ⊆ Icc a b := union_subset hBL koa
  have hWo₁ : ((sigma ∪ o₀) ∪ d₁) ∩ o₁ = q₁ := by
    ext x
    constructor
    · rintro ⟨(hx | hx) | hx, hxo⟩
      · exact rk5.subset ⟨Or.inl (Or.inl hx), hxo⟩
      · exact (Set.disjoint_left.mp hoo hx hxo).elim
      · exact rk5.subset ⟨Or.inr hx, hxo⟩
    · intro hx
      exact ⟨Or.inl (Or.inl (kn9 hx)), ho₁.1 hx⟩
  have a4L : (B ∪ C₀) ∩ C₁ = d₁ := by
    apply rk2 e0l hW hC₁ hWL kob
    · exact fun _ hx => hx.elim (fun h => Or.inl (Or.inr h))
        (fun h => Or.inr (rk6 h))
    · ext x
      constructor
      · rintro ⟨hxS, hxd | hxo⟩
        · exact hxd
        · exact hd₁.1 (hWo₁.subset ⟨hxS, hxo⟩)
      · intro hxd
        exact ⟨Or.inr hxd, Or.inl hxd⟩
    · obtain ⟨y, hy, hyq⟩ := ho₀.sdiff_nonempty
      refine ⟨y, ⟨Or.inr (hC₀.1 (Or.inr hy)), m56 hy⟩, ?_⟩
      rintro (hyd | hyo)
      · exact hyq (kn8.subset ⟨Or.inr hyd, hy⟩)
      · exact Set.disjoint_left.mp hoo hy hyo
  have abMT : (((sigma ∪ o₀) ∪ d₁) \ d₁).Nonempty := by
    obtain ⟨x, hx, hxq⟩ := ho₀.sdiff_nonempty
    exact ⟨x, Or.inl (Or.inr hx), fun hd => hxq (kn8.subset ⟨Or.inr hd, hx⟩)⟩
  have abMU : ((d₁ ∪ o₁) \ d₁).Nonempty := by
    obtain ⟨x, hx, hxq⟩ := ho₁.sdiff_nonempty
    exact ⟨x, Or.inr hx, fun hd => hxq (m55.subset ⟨hd, hx⟩)⟩
  have mTq := hW.f7j hC₁ hd₁
    subset_union_right subset_union_left abMT abMU a4L
  have hK : c8 ((ℝ × ℝ) × ℝ) ((B ∪ C₀) ∪ C₁)
      (frontier (Icc a b)) := by
    have hrest : (sigma ∪ o₀) ∩ d₁ = q₁ := by
      ext x
      constructor
      · rintro ⟨hx | hx, hxd⟩
        · exact rk4.subset ⟨hxd, hx⟩
        · have hxq := kn8.subset ⟨Or.inr hxd, hx⟩
          exact (Set.disjoint_left.mp hdd (hd₀.1 hxq) hxd).elim
      · intro hx
        exact ⟨Or.inl (kn9 hx), hd₁.1 hx⟩
    have hremove := kn7 hrest
    have hcap : (d₁ ∪ o₁) \ (d₁ \ q₁) = o₁ := by
      rw [union_comm d₁ o₁]
      exact kn7 ((inter_comm o₁ d₁).trans m55)
    rwa [hremove, hcap, ← cW] at mTq
  exact ⟨C₀, C₁, hC₀, hC₁, koa, kob, aWG, a4L,
    abMK e0l hK hL (union_subset hWL kob)⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
local notation "V" => ((ι → ℝ) × (κ → ℝ))
local notation "W" => lY ι κ (afI κ)
local notation "V3" => (Fin 3 → ℝ)
theorem dJR.abIL
    (I : dJR κ)
    (hdim : Fintype.card ι + Fintype.card κ = 3)
    (h : OpenPartialHomeomorph V V3)
    (hsource : closedBall (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ h.source)
    {N : Set V} (hN : IsOpen N)
    (fq : sphere (0 : ι → ℝ) 1 ×ˢ (univ : Set (κ → ℝ)) ⊆ N)
    (hPL : k7 h (h.source ∩ N))
    (wall : ∀ (U : TopologicalSpace.Opens W)
      (charts : Set (OpenPartialHomeomorph U V3)),
      b2X (fun c : charts => (c : OpenPartialHomeomorph U V3)))
    (brown : dhy) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧
      ∃ U : TopologicalSpace.Opens W,
        (U : Set W) =
          (ball (0 : ι → ℝ) b ×ˢ {bKt κ}ᶜ) ∪
            ({x : ι → ℝ | a < ‖x‖ ∧ ‖x‖ < b} ×ˢ univ) ∧
        ∃ (hU : Nonempty U)
          (d : V → OpenPartialHomeomorph W V3)
          (charts : Set (OpenPartialHomeomorph U V3))
          (c : OpenPartialHomeomorph U V3) (K S : Set U)
          (c0 : OpenPartialHomeomorph W V3) (D : Set W),
          let e := fun j : charts => (j : OpenPartialHomeomorph U V3)
          let R := (Subtype.val : U → W) ⁻¹'
            p7 ι κ (afI κ)
          aex ι κ (afI κ) d ∧
          j3 e R ∧ c ∈ charts ∧ IsCompact K ∧ K ⊆ R ∧ j3 e K ∧
          S ⊆ interior R ∧ Nonempty (oG e S) ∧
          Disjoint (frontier R) S ∧ frontier K = frontier R ∪ S ∧
          frontier ((Subtype.val : R → U) ⁻¹' K) = (Subtype.val : R → U) ⁻¹' S ∧
          (Subtype.val : R → U) ⁻¹' frontier R ⊆
            interior ((Subtype.val : R → U) ⁻¹' K) ∧
          (∀ x ∈ closedBall (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) 2,
            ∃ (z : U) (hzR : z ∈ R), (z : W) = (x.1, QuotientAddGroup.mk x.2) ∧
              z ∈ c.source ∧ c z = h x ∧
                (⟨z, hzR⟩ : R) ∈ interior ((Subtype.val : R → U) ⁻¹' K)) ∧
          (∀ (j : charts) i,
            (((d i).subtypeRestr hU).restr
              {z : U | a < ‖(z : W).1‖ ∧ ‖(z : W).1‖ < b}).symm.trans (e j) ∈
                jz V3) ∧
          (∀ x : ι → ℝ, (x, bKt κ) ∈ c0.source) ∧
          D = p7 ι κ (afI κ) \
            ((Subtype.val : U → W) '' ((Subtype.val : R → U) ''
              interior ((Subtype.val : R → U) ⁻¹' K))) ∧
          IsCompact D ∧ D ⊆ interior (p7 ι κ (afI κ)) ∧
          frontier D = (Subtype.val : U → W) '' S ∧ D ⊆ c0.source ∧
          (∀ y : U, y ∈ interior R → ((y : W) ∈ D ↔ y ∉ interior K)) ∧
          ((Subtype.val : U → W) '' K) ∪ D =
            p7 ι κ (afI κ) ∧
          ((Subtype.val : U → W) '' K) ∩ D = (Subtype.val : U → W) '' S ∧
          aPk V3 D ((Subtype.val : U → W) '' S) := by
  classical
  obtain ⟨a, b, ha, ha1, hb, U, hUeq, hU, d, charts, c, K, S,
    hd, he, hc, hK, hKR, heK, aVG, hs, hdis, aHS, bkK,
    alI, lP, ad6, c0, hc0, rlG⟩ :=
    I.abOn hdim h hsource hN fq hPL wall
  let : Nonempty U := hU
  let : Fact (0 < 4 * (128 : ℝ)) := ⟨by norm_num⟩
  let T := ((κ → ℝ) ⧸ (afI κ).toAddSubgroup)
  let : CompactSpace T := (aHc κ).symm.compactSpace
  let H := p7 ι κ (afI κ)
  let R : Set U := (Subtype.val : U → W) ⁻¹' H
  let D := H \ ((Subtype.val : U → W) '' ((Subtype.val : R → U) ''
    interior ((Subtype.val : R → U) ⁻¹' K)))
  have hH : IsCompact H := (isCompact_closedBall (0 : ι → ℝ) 1).prod isCompact_univ
  have hHU : frontier H ⊆ (U : Set W) := by
    intro x hx
    have hHS : frontier H = sphere (0 : ι → ℝ) 1 ×ˢ univ := by
      simp only [H, p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    have hnorm : ‖x.1‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using (hHS.subset hx).1
    rw [hUeq]
    exact Or.inr ⟨⟨by simpa only [hnorm] using ha1, by simpa only [hnorm] using hb⟩,
      mem_univ _⟩
  obtain ⟨hD, blO, bhB, bJd⟩ :=
    j3.rju hH hHU hK heK aVG aHS alI
  obtain ⟨s⟩ := hs
  have hball := j3.abIW brown hH hHU hK heK
    aVG aHS alI s c0 rlG
  have hcover : ((Subtype.val : U → W) '' K) ∪ D = H := by
    apply Subset.antisymm
    · intro x hx
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · exact hKR hy
      · exact hx.1
    · intro x hx
      by_cases hxD : x ∈ D
      · exact Or.inr hxD
      · have hi : x ∈ (Subtype.val : U → W) '' ((Subtype.val : R → U) ''
            interior ((Subtype.val : R → U) ⁻¹' K)) := by
          by_contra hn
          exact hxD ⟨hx, hn⟩
        obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := hi
        have hzK : z ∈ (Subtype.val : R → U) ⁻¹' K := interior_subset hz
        exact Or.inl ⟨(z : U), hzK, rfl⟩
  have nZ : ((Subtype.val : U → W) '' K) ∩ D = (Subtype.val : U → W) '' S := by
    apply Subset.antisymm
    · rintro x ⟨⟨y, hy, rfl⟩, hyD⟩
      let z : R := ⟨y, hKR hy⟩
      have hzf : z ∈ frontier ((Subtype.val : R → U) ⁻¹' K) := by
        refine ⟨subset_closure hy, ?_⟩
        intro hi
        exact hyD.2 ⟨y, ⟨z, hi, rfl⟩, rfl⟩
      have hyS : y ∈ S := bkK.subset hzf
      exact ⟨y, hyS, rfl⟩
    · rintro x ⟨y, hy, rfl⟩
      have hyR : y ∈ R := interior_subset (aVG hy)
      let z : R := ⟨y, hyR⟩
      have hzf : z ∈ frontier ((Subtype.val : R → U) ⁻¹' K) := bkK.symm.subset hy
      have hyK : y ∈ K :=
        (hK.isClosed.preimage
          (continuous_subtype_val : Continuous (Subtype.val : R → U))).frontier_subset hzf
      refine ⟨⟨y, hyK, rfl⟩, hyR, ?_⟩
      rintro ⟨w, ⟨v, hv, hvw⟩, hwy⟩
      have hvz : v = z := Subtype.ext
        (Subtype.ext ((congrArg Subtype.val hvw).trans hwy))
      exact hzf.2 (hvz ▸ hv)
  exact ⟨a, b, ha, ha1, hb, U, hUeq, hU, d, charts, c, K, S, c0, D,
    hd, he, hc, hK, hKR, heK, aVG, ⟨s⟩, hdis, aHS, bkK,
    alI, lP, ad6, hc0, rfl, hD, blO, bhB, rlG,
    bJd, hcover, nZ, hball⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {X α : Type*} [Qb X] [T2Space X]
  {e : α → Qa X (Fin 3 → ℝ)} {D : Set X}
local notation "V3" => (Fin 3 → ℝ)
theorem oG.abGB
    (s : oG e (frontier D))
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hD : Qe D) (hne : (interior D).Nonempty)
    (i : α) (lC : D ⊆ (e i).source) :
    Nonempty (adW e D (frontier D)) := by
  let c := e i
  have m5c : frontier D ⊆ c.source := hD.isClosed.frontier_subset.trans lC
  have jU : Qe (c '' D) := hD.image_of_continuousOn (c.continuousOn.mono lC)
  have m5d : c '' D ⊆ c.target := by
    rintro y ⟨x, hx, rfl⟩
    exact c.map_source (lC hx)
  have himage : c.IsImage D (c '' D) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact c.injOn (lC hy) hx hyx ▸ hy
    · exact fun hy => mem_image_of_mem c hy
  have rjZ : frontier (c '' D) = c '' frontier D := by
    have h := himage.frontier.image_eq
    rw [inter_eq_right.mpr m5c,
      inter_eq_right.mpr (jU.isClosed.frontier_subset.trans m5d)] at h
    exact h.symm
  have rj0 : (interior (c '' D)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨c x, (himage.interior.apply_mem_iff (lC (interior_subset hx))).mpr hx⟩
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let L := K.aVZ (closedBall (0 : V3) 1)
  have hL : L.faces.Finite := K.a8i _ hK
  have hLs : L.space = sphere (0 : V3) 1 := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKB,
      frontier_closedBall _ one_ne_zero]
  have iPG : fF (c ∘ s.map) (sphere (0 : V3) 1) := by
    rw [← hLs]
    apply (show e5 e s.map L.space from
      hLs.symm ▸ s.afd).dIF lV L hL i
    intro x hx
    rw [s.map_eq ⟨x, hLs ▸ hx⟩]
    exact m5c (s.parametrization ⟨x, hLs ▸ hx⟩).property
  let sc : frontier D ≃ₜ c '' frontier D :=
    c.homeomorphOfImageSubsetSource m5c rfl
  let azv := s.parametrization.trans sc
  have abJD : azv.f8 := by
    refine ⟨c ∘ s.map, iPG, ?_⟩
    intro x
    exact congrArg c (s.map_eq x).symm
  let model := azv.symm.trans (Homeomorph.setCongr
    (frontier_closedBall (0 : V3) one_ne_zero).symm)
  have oq : model.f8 := abJD.symm.setCongr rfl
    (frontier_closedBall (0 : V3) one_ne_zero).symm
  obtain ⟨J, hJ, bze, hDJ⟩ := jU.bYC
  have bWx : (interior J.space).Nonempty :=
    (rj0.mono interior_subset).mono hDJ
  have aMn := oq.egB
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ (by simp) (by simp)
    (J.adC hJ) bze bWx
    ((image_mono hD.isClosed.frontier_subset).trans hDJ) J hJ rfl
  have hball := rj1 aMn
    jU.isClosed rj0 rjZ hDJ
  let q : D ≃ₜ c '' D := c.homeomorphOfImageSubsetSource lC rfl
  let linear : ((ℝ × ℝ) × ℝ) ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨b, hb, fq⟩ := hball.aXz linear
  obtain ⟨f, hf, hfeq⟩ := hb.symm
  have ebm : MapsTo f (closedBall (0 : V3) 1) c.target := by
    intro x hx
    rw [← hfeq ⟨x, hx⟩]
    exact m5d (b.symm ⟨x, hx⟩).property
  have hPL : e5 e (c.symm ∘ f) (closedBall (0 : V3) 1) := by
    have hf' := hf
    obtain ⟨T, hT, hTs, _⟩ := hf'
    rw [← hTs]
    apply cwN T hT
      (by simpa only [hTs] using hf) i
    simpa only [hTs] using ebm
  refine ⟨{
    aoY := hD.isClosed.frontier_subset
    parametrization := b.symm.trans q.symm
    map := c.symm ∘ f
    map_eq := ?_
    afd := hPL
    aBy := ?_
  }⟩
  · intro x
    change c.symm (f x) = c.symm (b.symm x)
    exact congrArg c.symm (hfeq x).symm
  · intro x
    change c.symm (b.symm x) ∈ frontier D ↔ (x : V3) ∈ sphere (0 : V3) 1
    rw [himage.frontier.symm_apply_mem_iff (m5d (b.symm x).property),
      rjZ, fq, b.apply_symm_apply, frontier_closedBall _ one_ne_zero]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Io" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
theorem abJy {E : Type*}
    [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {R D : Set E} {b : D2 ≃ₜ D} (P : bRe R b)
    (e : frontier atW ≃ₜ frontier R) (he : e.f8)
    (fq : ∀ (x : Q2) (hx : bVe x ∈ frontier atW),
      (b ⟨x, sphere_subset_closedBall x.property⟩ : E) =
        e ⟨bVe x, hx⟩) :
    ∃ F : (V2 × ℝ) → E, fF F (Q2 ×ˢ I) ∧
      InjOn F (Q2 ×ˢ I) ∧ MapsTo F (Q2 ×ˢ I) (frontier R) ∧
      (∀ x ∈ Q2, F (x, 0) = P.map (x, 0)) ∧
      IsOpen ((Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io))) ∧
      ∀ (p : V2 × ℝ) (_hp : p ∈ Q2 ×ˢ I)
        (hs : aK4 p ∈ frontier atW),
        F p = e ⟨aK4 p, hs⟩ := by
  obtain ⟨v, hv, heval⟩ := he
  obtain ⟨hstd, abJZ, dZ2, hzero, hopen⟩ := knP
  let F : (V2 × ℝ) → E := v ∘ aK4
  have hF : fF F (Q2 ×ˢ I) := hv.comp hstd dZ2
  have hvalue (p : V2 × ℝ) (hs : aK4 p ∈ frontier atW) :
      F p = e ⟨aK4 p, hs⟩ :=
    (heval ⟨aK4 p, hs⟩).symm
  have hFi : InjOn F (Q2 ×ˢ I) := by
    intro p hp q hq hpq
    apply abJZ hp hq
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hvalue p (dZ2 hp)).symm.trans (hpq.trans (hvalue q (dZ2 hq))))))
  have hFm : MapsTo F (Q2 ×ˢ I) (frontier R) := by
    intro p hp
    rw [hvalue p (dZ2 hp)]
    exact (e ⟨aK4 p, dZ2 hp⟩).property
  have hcenter (x : V2) (hx : x ∈ Q2) : F (x, 0) = P.map (x, 0) := by
    have hp : (x, (0 : ℝ)) ∈ Q2 ×ˢ I := ⟨hx, by norm_num⟩
    have hz : aK4 (x, 0) = bVe x := hzero ⟨x, hx⟩
    have hs : bVe x ∈ frontier atW := hz ▸ dZ2 hp
    have hbe := fq ⟨x, hx⟩ hs
    have harg : (⟨aK4 (x, 0), dZ2 hp⟩ : frontier atW) =
        ⟨bVe x, hs⟩ := Subtype.ext hz
    exact (hvalue (x, 0) (dZ2 hp)).trans
      ((congrArg (fun y : frontier atW => (e y : E)) harg).trans
        (hbe.symm.trans (P.central ⟨x, sphere_subset_closedBall hx⟩).symm))
  have aKF : (Subtype.val : frontier R → E) ⁻¹' (F '' (Q2 ×ˢ Io)) =
      e.symm ⁻¹' ((Subtype.val : frontier atW → W) ⁻¹'
        (aK4 '' (Q2 ×ˢ Io))) := by
    ext y
    constructor
    · rintro ⟨p, hp, hpy⟩
      have hpI : p ∈ Q2 ×ˢ I := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
      have hey : e ⟨aK4 p, dZ2 hpI⟩ = y :=
        Subtype.ext ((hvalue p (dZ2 hpI)).symm.trans hpy)
      have wL := congrArg e.symm hey
      rw [e.symm_apply_apply] at wL
      exact ⟨p, hp, congrArg Subtype.val wL⟩
    · rintro ⟨p, hp, hpy⟩
      have hpI : p ∈ Q2 ×ˢ I := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
      have wL : (⟨aK4 p, dZ2 hpI⟩ : frontier atW) =
          e.symm y := Subtype.ext hpy
      refine ⟨p, hp, ?_⟩
      rw [hvalue p (dZ2 hpI), wL, e.apply_symm_apply]
  refine ⟨F, hF, hFi, hFm, hcenter, ?_, fun p _ hs => hvalue p hs⟩
  rw [aKF]
  exact hopen.preimage e.symm.continuous
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "T" => ((bjR.Circle × bjR.Circle) × bjR.Circle)
local notation "V" => ayp.Ambient
local notation "V3" => (Fin 3 → ℝ)
theorem abI6
    (h : OpenPartialHomeomorph V V3) (hsource : h.source = univ) :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    let p := AddCircle.bRf (4 * (16 : ℝ)) 0
    let Y := ({p}ᶜ : Set T)
    ∃ (f : T → V) (e : Y → OpenPartialHomeomorph Y V3),
      IsLocalHomeomorphOn f Y ∧ j3 e univ ∧
      (∀ i, EqOn (e i) (fun x : Y => h (f x)) (e i).source) ∧
      ∃ (r : ℝ) (i : Y), 0 < r ∧ r ≤ 1 / 64 ∧
        ∀ y : V, ‖y‖ ≤ r →
          ∃ z : Y, (z : T) = (((y.1.1 : bjR.Circle),
              (y.1.2 : bjR.Circle)), (y.2 : bjR.Circle)) ∧
            z ∈ (e i).source ∧ e i z = h y := by
  classical
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let Q := AddCircle.bRf (4 * (16 : ℝ))
  let p : T := Q 0
  let Y : Set T := {p}ᶜ
  let q : V → T := fun y =>
    (((y.1.1 : bjR.Circle), (y.1.2 : bjR.Circle)),
      (y.2 : bjR.Circle))
  obtain ⟨f, hf, nT, _⟩ := bjR.abI7
  have hY : IsOpen Y := isClosed_singleton.isOpen_compl
  have hcomp : IsLocalHomeomorphOn (h ∘ f) Y :=
    (IsLocalHomeomorphOn.OpenPartialHomeomorph.isLocalHomeomorphOn h).comp hf
      (fun _ _ => hsource.symm ▸ mem_univ _)
  obtain ⟨e, he, heq, _, lV⟩ :=
    (hcomp.iYP hY).abI8
  have hdomain : j3 e univ := {
    cover := fun x => ⟨x, he x⟩
    compatible := lV
    closed := isClosed_univ
    halfspace := by intro x hx; simp only [frontier_univ, mem_empty_iff_false] at hx
  }
  have hQ0 : (0 : V) ∈ Q.source := by
    rw [AddCircle.e4t]
    norm_num
  have abI9 : (p.1.1 ≠ 0 ∧ p.1.2 ≠ 0) ∧ p.2 ≠ 0 := by
    have hp := Q.map_source hQ0
    rw [AddCircle.rjA] at hp
    exact hp
  have hzero : q 0 ∈ Y := by
    change q 0 ∉ {p}
    intro hz
    have emC : q 0 = p := mem_singleton_iff.mp hz
    exact abI9.1.1 (congrArg (fun z : T => z.1.1) emC.symm)
  let i : Y := ⟨q 0, hzero⟩
  let U : Set T := (Subtype.val : Y → T) '' (e i).source
  have hU : IsOpen U := hY.isOpenMap_subtype_val _ (e i).open_source
  have h0U : q 0 ∈ U := ⟨i, he i, rfl⟩
  have hq : Continuous q :=
    (((AddCircle.continuous_mk' (4 * (16 : ℝ))).comp
      (continuous_fst.comp continuous_fst)).prodMk
      ((AddCircle.continuous_mk' (4 * (16 : ℝ))).comp
        (continuous_snd.comp continuous_fst))).prodMk
          ((AddCircle.continuous_mk' (4 * (16 : ℝ))).comp continuous_snd)
  obtain ⟨epsilon, hepsilon, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hq) 0 h0U
  let r : ℝ := min (epsilon / 2) (1 / 64)
  have hr : 0 < r := lt_min (half_pos hepsilon) (by norm_num)
  have dsP : r ≤ 1 / 64 := min_le_right _ _
  have byH : r < epsilon := (min_le_left _ _).trans_lt (half_lt_self hepsilon)
  refine ⟨f, e, hf, hdomain, heq, r, i, hr, dsP, ?_⟩
  intro y hy
  have hyU : q y ∈ U := hball (mem_ball_zero_iff.mpr (hy.trans_lt byH))
  obtain ⟨z, hz, hzq⟩ := hyU
  have aae : (|y.1.1| ≤ 1 / 64 ∧ |y.1.2| ≤ 1 / 64) ∧ |y.2| ≤ 1 / 64 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using hy.trans dsP
  have hfy : f (q y) = y := nT y.1.1 y.1.2 y.2
    aae.1.1 aae.1.2 aae.2
  refine ⟨z, hzq, hz, ?_⟩
  rw [heq i hz]
  change h (f (z : T)) = h y
  rw [hzq, hfy]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {E F : Type*}
  [Qc E] [Qd ℝ E] [FiniteDimensional ℝ E]
  [Qc F] [Qd ℝ F] [FiniteDimensional ℝ F]
theorem abOS
    (hdim : Module.finrank ℝ E = 3) {R : Set E}
    (hR : Qe R) (hne : (interior R).Nonempty)
    {C : Set F} (hC : Qe C) (hcv : Convex ℝ C)
    (aYC : (interior C).Nonempty) (fvM : Module.finrank ℝ F = 3)
    (e : frontier R ≃ₜ frontier C) (he : e.f8) :
    c8 ((ℝ × ℝ) × ℝ) R (frontier R) := by
  obtain ⟨J, hJ, bze, hRJ⟩ := hR.bYC
  have bWx : (interior J.space).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hRJ (interior_subset hx)⟩
  have aMn := he.egB hC hcv aYC fvM hdim
    (J.adC hJ) bze bWx
    (hR.isClosed.frontier_subset.trans hRJ) J hJ rfl
  exact rj1
    aMn hR.isClosed hne rfl hRJ
namespace afP
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
omit [FiniteDimensional ℝ E] in
theorem rkR {A B : Set E}
    {a b : ℝ} (hab : a < b)
    (side : (Q2 ×ˢ Icc a b) ≃ₜ A)
    (caps : (D2 ×ˢ ({a, b} : Set ℝ)) ≃ₜ B)
    (kH : side.f8) (adJ : caps.f8)
    (adq : ∀ x : Q2 ×ˢ Icc a b,
      (x : V2 × ℝ).2 ∈ ({a, b} : Set ℝ) ↔ (side x : E) ∈ B)
    (hagree : ∀ (x : V2 × ℝ) (hs : x ∈ Q2 ×ˢ Icc a b)
      (hc : x ∈ D2 ×ˢ ({a, b} : Set ℝ)),
      (side ⟨x, hs⟩ : E) = caps ⟨x, hc⟩) :
    ∃ H : frontier (D2 ×ˢ Icc a b) ≃ₜ (A ∪ B : Set E),
      H.f8 ∧
      (∀ (x : Q2 ×ˢ Icc a b) (hx : (x : V2 × ℝ) ∈ frontier (D2 ×ˢ Icc a b)),
        (H ⟨x, hx⟩ : E) = side x) ∧
      ∀ (x : D2 ×ˢ ({a, b} : Set ℝ))
        (hx : (x : V2 × ℝ) ∈ frontier (D2 ×ˢ Icc a b)),
        (H ⟨x, hx⟩ : E) = caps x := by
  have cW : frontier (D2 ×ˢ Icc a b) =
      (Q2 ×ˢ Icc a b) ∪ (D2 ×ˢ ({a, b} : Set ℝ)) := by
    rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
      frontier_closedBall _ one_ne_zero, frontier_Icc hab.le, union_comm]
  have hinter (x : Q2 ×ˢ Icc a b) :
      (x : V2 × ℝ) ∈ D2 ×ˢ ({a, b} : Set ℝ) ↔ (side x : E) ∈ B := by
    change ((x : V2 × ℝ).1 ∈ D2 ∧ (x : V2 × ℝ).2 ∈ ({a, b} : Set ℝ)) ↔ _
    exact (and_iff_right (sphere_subset_closedBall x.property.1)).trans (adq x)
  obtain ⟨H, hH, hHs, hHc⟩ :=
    Homeomorph.a8h side caps kH adJ hinter hagree
  refine ⟨(Homeomorph.setCongr cW).trans H, hH.setCongr cW.symm rfl, ?_, ?_⟩
  · intro x hx
    exact hHs x
  · intro x hx
    exact hHc x
theorem abMh
    (hdim : Module.finrank ℝ E = 3) {R A B : Set E}
    (hR : Qe R) (hne : (interior R).Nonempty)
    (cW : frontier R = A ∪ B) {a b : ℝ} (hab : a < b)
    (side : (Q2 ×ˢ Icc a b) ≃ₜ A)
    (caps : (D2 ×ˢ ({a, b} : Set ℝ)) ≃ₜ B)
    (kH : side.f8) (adJ : caps.f8)
    (adq : ∀ x : Q2 ×ˢ Icc a b,
      (x : V2 × ℝ).2 ∈ ({a, b} : Set ℝ) ↔ (side x : E) ∈ B)
    (hagree : ∀ (x : V2 × ℝ) (hs : x ∈ Q2 ×ˢ Icc a b)
      (hc : x ∈ D2 ×ˢ ({a, b} : Set ℝ)),
      (side ⟨x, hs⟩ : E) = caps ⟨x, hc⟩) :
    c8 ((ℝ × ℝ) × ℝ) R (frontier R) := by
  obtain ⟨H, hH, _, _⟩ := rkR hab side caps
    kH adJ adq hagree
  let e : frontier R ≃ₜ frontier (D2 ×ˢ Icc a b) :=
    (Homeomorph.setCongr cW).trans H.symm
  have he : e.f8 := by
    obtain ⟨f, hf, hfeq⟩ := hH.symm
    refine ⟨f, ?_, ?_⟩
    · rw [cW]
      exact hf
    · intro x
      exact hfeq ((Homeomorph.setCongr cW) x)
  have abOT : (interior (D2 ×ˢ Icc a b)).Nonempty := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    obtain ⟨t, hat, htb⟩ := exists_between hab
    exact ⟨(0, t), mem_ball_self zero_lt_one, hat, htb⟩
  have eEg : Module.finrank ℝ (V2 × ℝ) = 3 := by simp [Module.finrank_prod]
  exact abOS (E := E) (F := V2 × ℝ)
    hdim hR hne ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
    ((convex_closedBall (0 : V2) 1).prod (convex_Icc a b)) abOT eEg e he
end afP
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
  (i : Fin (F.event T hT).w6) (hi : i ∉ S)
local notation "A" => aN5 F T hT P (insert i S)
local notation "X" => aN5 F T hT P S
local notation "B₀" => aMa F T hT P S i false
local notation "B₁" => aMa F T hT P S i true
local notation "E" => cDS F T hT P S i
local notation "c" => bQF F T hT P S i hi
variable (C : ahm (aN5 F T hT P (insert i S)))
  (p : aqG.{u}.carrier)
  {a b k eta : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (hb : 0 < b) (hba : b < a) (hk : 0 < k) (hk2 : k ≤ 1 / 2)
  (iLA : eta ≤ 1 / 8) (aam : b / a < eta)
  (hB₀ : (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
  (hB₁ : (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
local notation "D₀" => bNa B₀ C p ha ha8 hB₀
local notation "D₁" => bNa B₁ C p ha ha8 hB₁
local notation "WS" => efN C p ha ha8 B₀ B₁ hB₀ hB₁
variable (H : @ae2 (aqG.{u}).carrier
    (aqG.{u}).topologicalSpace (aqG.{u}).chartedSpace
      ((bNa (aMa F T hT P S i false) C p ha ha8 hB₀).closedBall ∪
        (bNa (aMa F T hT P S i true) C p ha ha8 hB₁).closedBall)ᶜ)
  (bP7 azj : Diffeomorph (𝓡 2) (𝓡 2) aZ aZ ∞)
  (jG : ∀ z : aZ, ∀ s : ℝ, 0 < s → s < eta →
    H.inverse ((bNa (aMa F T hT P S i true) C p ha ha8 hB₁).map
      ((1 + s) • z.val)) = (azj z, k * s))
  (j4 : ∀ z : aZ, ∀ s : ℝ, 0 < s → s < eta →
    H.inverse ((bNa (aMa F T hT P S i false) C p ha ha8 hB₀).map
      ((1 + s) • z.val)) = (bP7 z, 1 - k * s))
local notation "beta" => iLB bP7 azj (Diffeomorph.refl (𝓡 2) aZ ∞)
local notation "G" => kbD F T hT P S i hi C p ha ha8 hB₀ hB₁ H beta
local notation "UA" => eZU F T hT P S i C
local notation "VB" => kbC F T hT P S i C p ha ha8 hB₀ hB₁ H beta
local notation "DB" => f5q C p ha ha8 B₀ B₁ hB₀ hB₁ H beta
include ha ha8 hb hba aam jG j4 in
theorem aaj2 (z : e8)
    (hz : z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1) (hz0 : z.2 ≠ 0) :
    (G).map (b7w c b z) =
      cUT beta (azj z.1, (k * (b / a)) * z.2) := by
  rw [aajT]
  have hq : 0 < b / a := div_pos hb ha
  rcases lt_or_gt_of_ne hz0 with hs | hs
  · have abK : 0 < -(b / a) * z.2 := mul_pos_of_neg_of_neg (neg_neg_of_pos hq) hs
    have mCy : -(b / a) * z.2 < eta := by
      have h := mul_lt_mul_of_pos_left hz.2.1 hq
      nlinarith
    rw [aaj3 F T hT P S i hi C p ha ha8 hb hba hB₀ z.1
      ⟨hz.2.1, hs⟩]
    rw [qHZ,
      show 1 - (b / a) * z.2 = 1 + (-(b / a) * z.2) by ring,
      j4 z.1 (-(b / a) * z.2) abK mCy,
      show 1 - k * (-(b / a) * z.2) = 1 + (k * (b / a)) * z.2 by ring,
      aajD]
    rfl
  · have abK : 0 < (b / a) * z.2 := mul_pos hq hs
    have mCy : (b / a) * z.2 < eta :=
      (mul_lt_mul_of_pos_left hz.2.2 hq).trans_le (by simpa only [mul_one] using aam.le)
    rw [aaj4 F T hT P S i hi C p ha ha8 hb hba hB₁ z.1
      ⟨hs, hz.2.2⟩]
    rw [qHZ,
      jG z.1 ((b / a) * z.2) abK mCy]
    rw [mul_assoc]
include ha ha8 hb hba hk hk2 iLA aam jG j4 in
theorem aagH :
    ∃ Q : ak4 X (bwE.{u} beta)
      (UA ∪ brF c) (DB).closedBallᶜ,
      IsOpen (UA ∪ brF c) ∧
      ∀ y ∈ WS, Q.inverse ((cDP.{u} D₀ D₁ H beta).map y) =
        (E).map ((coI C p).inverse y) := by
  have hb1 : b ≤ 1 := by linarith
  have oM : 0 < k * (b / a) := mul_pos hk (div_pos hb ha)
  have oT : 2 * ((k * (b / a)) * 1) ≤ 1 := by
    have hq : 0 < b / a := div_pos hb ha
    have hq8 : b / a < 1 / 8 := aam.trans_le iLA
    nlinarith [mul_le_mul_of_nonneg_left hk2 hq.le]
  let cA := gPP c hb hb1 (iKG F T hT P S i hi)
  let cB := mCt beta azj oM 1 oT
  have hcA : cA.source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 := rfl
  have hcB : cB.source = Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    aajz beta azj oM 1 oT
  have qKV : brF cA = brF c :=
    z9E c hb hb1 (iKG F T hT P S i hi)
  have mCz : brF cB = cUS beta :=
    aajA beta azj oM 1 oT
  have hUA : Disjoint UA (brF cA) := by
    rw [qKV]
    exact aajQ F T hT P S i hi C
  have hVB : Disjoint VB (brF cB) := by
    rw [mCz]
    exact aajS F T hT P S i C p ha ha8 hB₀ hB₁ H beta
  have hmatch : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1, z.2 ≠ 0 → (G).map (cA z) = cB z := by
    intro z hz hz0
    exact aaj2 F T hT P S i hi C p ha ha8 hb hba aam
      hB₀ hB₁ H bP7 azj jG j4 z hz hz0
  have eBl : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1, z.2 ≠ 0 → cA z ∈ UA := by
    intro z hz hz0
    exact aaj5 F T hT P S i hi C ha8 hb hba hB₀ hB₁
      z.1 hz.2 hz0
  have mCA : ∀ z ∈ Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1, z.2 ≠ 0 → cB z ∈ VB := by
    intro z hz hz0
    rw [← hmatch z hz hz0]
    exact (G).aoi.subset ⟨cA z, eBl z hz hz0, rfl⟩
  have hUopen : IsOpen UA := aajP F T hT P S i hi C
  have hVopen : IsOpen VB := aajR F T hT P S i C p ha ha8 hB₀ hB₁ H beta
  let Q' := aaj6 cA cB G (by norm_num : (0 : ℝ) < 1)
    hcA hcB hUA hVB eBl mCA hmatch hUopen hVopen
  have hsrc : UA ∪ brF cA = UA ∪ brF c := by
    rw [qKV]
  have aKg : VB ∪ brF cB = (DB).closedBallᶜ := by
    rw [mCz]
    exact (aagW C p ha ha8 B₀ B₁ hB₀ hB₁ H beta).symm
  let Q : ak4 X (bwE.{u} beta)
      (UA ∪ brF c) (DB).closedBallᶜ := {
    map := Q'.map
    inverse := Q'.inverse
    aoi := by rw [← hsrc, ← aKg]; exact Q'.aoi
    axZ := by rw [← hsrc, ← aKg]; exact Q'.axZ
    tA := by rw [← hsrc]; exact Q'.tA
    z7 := by rw [← aKg]; exact Q'.z7
    agA := by rw [← hsrc]; exact Q'.agA
    yF := by rw [← aKg]; exact Q'.yF }
  refine ⟨Q, ?_, ?_⟩
  · rw [← hsrc]
    exact aaj7 cA (by norm_num : (0 : ℝ) < 1) hcA eBl hUopen
  · intro y hy
    have hnot : (cDP.{u} D₀ D₁ H beta).map y ∉
        brF cB := by
      rw [mCz]
      exact (cDP.{u} D₀ D₁ H beta).aoi.subset ⟨y, hy.2, rfl⟩
    change dXk cB cA (bYu G)
      ((cDP.{u} D₀ D₁ H beta).map y) = _
    rw [gQw cB cA (bYu G) hnot]
    exact aajV F T hT P S i hi C p ha ha8 hB₀ hB₁
      H beta hy
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
  (S : Set (Fin (F.event T hT).w6))
  (i : Fin (F.event T hT).w6) (hi : i ∉ S)
local notation "A" => aN5 F T hT P (insert i S)
local notation "X" => aN5 F T hT P S
local notation "B₀" => aMa F T hT P S i false
local notation "B₁" => aMa F T hT P S i true
local notation "E" => cDS F T hT P S i
local notation "c" => bQF F T hT P S i hi
variable (C : ahm (aN5 F T hT P (insert i S)))
  {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
  (hB₀ : (aMa F T hT P S i false).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
  (hB₁ : (aMa F T hT P S i true).map '' Metric.closedBall 0 (5 / 4) ⊆
    C.map '' Metric.ball 0 1)
local notation "D" => eZK C ha ha8
local notation "W" => efO C B₀ B₁
local notation "J" => C.map '' Metric.sphere 0 (3 / 2)
include hB₀ hB₁ in
theorem qKT :
    (B₀).closedBall ∪ (B₁).closedBall ⊆ C.map '' Metric.ball 0 1 := by
  apply Set.union_subset
  · exact (Set.image_mono (Metric.closedBall_subset_closedBall
      (by norm_num : (1 : ℝ) ≤ 5 / 4))).trans hB₀
  · exact (Set.image_mono (Metric.closedBall_subset_closedBall
      (by norm_num : (1 : ℝ) ≤ 5 / 4))).trans hB₁
include hi hB₀ hB₁ in
theorem gQv :
    (D).closedBallᶜ ⊆ bM9 F T hT P S (insert i S) (Set.subset_insert i S) := by
  rw [eZZ F T hT P S i hi]
  intro x hx ahJ
  exact hx (aabn C ha ha8
    (qKT F T hT P S i C hB₀ hB₁ ahJ))
include hi ha ha8 hB₀ hB₁ in
theorem kbE :
    J ⊆ bM9 F T hT P S (insert i S) (Set.subset_insert i S) := by
  have hdis := qGV C ha ha8
  rw [kaB] at hdis
  rw [eZZ F T hT P S i hi]
  intro x hx ahJ
  have hunit := qKT F T hT P S i C hB₀ hB₁ ahJ
  have hinner : x ∈ C.map '' Metric.ball 0 (3 / 2) :=
    (Set.image_mono (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3 / 2))) hunit
  exact Set.disjoint_left.mp hdis hx (Or.inl hinner)
include hi hB₀ hB₁ in
theorem aajW :
    (D).closedBallᶜ ∪ W ∪ J =
      (bM9 F T hT P S (insert i S) (Set.subset_insert i S) : Set (A).carrier) := by
  apply Set.Subset.antisymm
  · exact Set.union_subset
      (Set.union_subset
        (gQv F T hT P S i hi C ha ha8 hB₀ hB₁)
        (gQt F T hT P S i hi C))
      (kbE F T hT P S i hi C ha ha8 hB₀ hB₁)
  · intro x hx
    have bYw : x ∉ (B₀).closedBall ∪ (B₁).closedBall :=
      (eZZ F T hT P S i hi).subset hx
    by_cases hclosed : x ∈ (D).closedBall
    · rw [kaC] at hclosed
      obtain ⟨v, hv, rfl⟩ := hclosed
      have aB7 : ‖v‖ ≤ 3 / 2 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hv
      rcases lt_or_eq_of_le aB7 with hlt | heq
      · exact Or.inl (Or.inr ⟨⟨v, by
          simpa only [Metric.mem_ball, dist_zero_right] using hlt, rfl⟩, bYw⟩)
      · exact Or.inr ⟨v, by
          simpa only [Metric.mem_sphere, dist_zero_right] using heq, rfl⟩
    · exact Or.inl (Or.inl hclosed)
def f5r : Set (X).carrier := (E).map '' (D).closedBallᶜ
def kbh : Set (X).carrier := (E).map '' J
include hi hB₀ hB₁ in
noncomputable def aagI :
    ak4 A X (D).closedBallᶜ
      (f5r F T hT P S i C ha ha8) :=
  eA3 E (D).closedBallᶜ
    (gQv F T hT P S i hi C ha ha8 hB₀ hB₁)
include hi hB₀ hB₁ in
theorem aagP :
    IsOpen (f5r F T hT P S i C ha ha8) := by
  let e := bM7 E
    (bM9 F T hT P S (insert i S) (Set.subset_insert i S)).isOpen
    (dfQ F T hT P S (insert i S) (Set.subset_insert i S)).isOpen
  exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (bGR D 1 (by norm_num)).isClosed.isOpen_compl
    (gQv F T hT P S i hi C ha ha8 hB₀ hB₁)
include hi hB₀ hB₁ in
theorem aagQ :
    Disjoint (f5r F T hT P S i C ha ha8)
      (eZU F T hT P S i C ∪ brF c) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ (hinner | agO)
  · obtain ⟨z, hz, hzx⟩ := hinner
    have heq : z = x := (E).tA.injOn
      (gQt F T hT P S i hi C hz)
      (gQv F T hT P S i hi C ha ha8 hB₀ hB₁ hx) hzx
    apply hx
    rw [kaC]
    exact heq ▸ (Set.image_mono Metric.ball_subset_closedBall hz.1)
  · have htarget := (E).aoi.subset ⟨x,
      gQv F T hT P S i hi C ha ha8 hB₀ hB₁ hx, rfl⟩
    exact ((gQu F T hT P S i hi).subset htarget) agO
include hi hB₀ hB₁ in
theorem aagR :
    Disjoint (kbh F T hT P S i C)
      (f5r F T hT P S i C ha ha8 ∪
        (eZU F T hT P S i C ∪ brF c)) := by
  have hdis := qGV C ha ha8
  rw [kaB] at hdis
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ (o9 | hinner | agO)
  · obtain ⟨z, hz, hzx⟩ := o9
    have heq : z = x := (E).tA.injOn
      (gQv F T hT P S i hi C ha ha8 hB₀ hB₁ hz)
      (kbE F T hT P S i hi C ha ha8 hB₀ hB₁ hx) hzx
    exact Set.disjoint_left.mp hdis hx (Or.inr (heq ▸ hz))
  · obtain ⟨z, hz, hzx⟩ := hinner
    have heq : z = x := (E).tA.injOn
      (gQt F T hT P S i hi C hz)
      (kbE F T hT P S i hi C ha ha8 hB₀ hB₁ hx) hzx
    exact Set.disjoint_left.mp hdis hx (Or.inl (heq ▸ hz.1))
  · have htarget := (E).aoi.subset ⟨x,
      kbE F T hT P S i hi C ha ha8 hB₀ hB₁ hx, rfl⟩
    exact ((gQu F T hT P S i hi).subset htarget) agO
include hi hB₀ hB₁ in
theorem aajX :
    f5r F T hT P S i C ha ha8 ∪
      eZU F T hT P S i C ∪ kbh F T hT P S i C =
        (dfQ F T hT P S (insert i S) (Set.subset_insert i S) : Set (X).carrier) := by
  change (E).map '' (D).closedBallᶜ ∪ (E).map '' W ∪ (E).map '' J = _
  rw [← Set.image_union, ← Set.image_union,
    aajW F T hT P S i hi C ha ha8 hB₀ hB₁]
  exact (E).aoi
include hB₀ hB₁ in
theorem aagS :
    f5r F T hT P S i C ha ha8 ∪
      (eZU F T hT P S i C ∪ brF c) ∪
        kbh F T hT P S i C = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro x _
  by_cases agO : x ∈ brF c
  · exact Or.inl (Or.inr (Or.inr agO))
  · have htarget : x ∈ dfQ F T hT P S (insert i S)
        (Set.subset_insert i S) := by
      exact (gQu F T hT P S i hi).symm.subset agO
    have himage := (aajX F T hT P S i hi C ha ha8
      hB₀ hB₁).symm.subset htarget
    rcases himage with (o9 | hinner) | aaW
    · exact Or.inl (Or.inl o9)
    · exact Or.inl (Or.inr (Or.inl hinner))
    · exact Or.inr aaW
end PoincareMT.M38
end
