/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Lattice
import PoincareCore.Part239
import PoincareCore.Part236
import PoincareCore.Part237
import PoincareCore.Part238
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => IsCompact
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace adw
theorem zXf
    {v : E3} {g : S2 → E3} {B : Set Real}
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    {c : Real} (hc : c ∈ B) :
    ∃ ε : Real, 0 < ε ∧
      (fun q => inner Real v (g q)) ⁻¹' Icc (c - ε) (c + ε) ⊆ interior C ∧
      ∀ D ∈ L, Disjoint (D.chart '' closedBall 0 1)
        ((fun q => inner Real v (g q)) ⁻¹' Icc (c - ε) (c + ε)) := by
  obtain ⟨ε, hε, o8, _⟩ := qAu L hc
  have hdisjoint (D : adw v g B) (hD : D ∈ L) :
      Disjoint (D.chart '' closedBall 0 1)
        ((fun q => inner Real v (g q)) ⁻¹' Icc (c - ε) (c + ε)) := by
    apply Set.disjoint_left.mpr
    rintro q ⟨x, hx, rfl⟩ hq
    have hbounds : inner Real v (D.parametrization x) ∈ Icc (c - ε) (c + ε) := by
      rwa [← D.bGJ x hx]
    have habs : |inner Real v (D.parametrization x) - c| ≤ ε :=
      abs_le.mpr ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
    exact (not_le_of_gt (o8 D hD x hx)) habs
  refine ⟨ε, hε, ?_, hdisjoint⟩
  intro q hq
  have hqC : q ∈ C := by
    rw [lP]
    rintro hmem
    simp only [mem_iUnion] at hmem
    obtain ⟨D, hD, hqD⟩ := hmem
    exact Set.disjoint_left.mp (hdisjoint D hD) (image_mono ball_subset_closedBall hqD) hq
  apply (mem_interior_iff_notMem_frontier hqC).mpr
  intro aCe
  rw [eZh L hpair lP] at aCe
  simp only [mem_iUnion] at aCe
  obtain ⟨D, hD, hqD⟩ := aCe
  exact Set.disjoint_left.mp (hdisjoint D hD) (image_mono sphere_subset_closedBall hqD) hq
end adw
namespace amr
theorem zXg
    {v : E3} {f g : S2 → E3} (P : amr v f g)
    (adJ : P.a4M) {B : Set Real} (hP : P.aIS B)
    {c : Real} (hc : c ∈ B) :
    ∃ ε : Real, 0 < ε ∧
      (fun q => inner Real v (g q)) ⁻¹' Icc (c - ε) (c + ε) ⊆ interior P.core := by
  obtain ⟨L, hpair, lP⟩ := P.iJz adJ hP
  obtain ⟨ε, hε, sW, _⟩ :=
    adw.zXf L hpair lP hc
  exact ⟨ε, hε, sW⟩
end amr
namespace ama
variable {f : S2 → E3} (M : ama f)
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
include hg hP adJ hp hc
theorem qAC :
    ∃ ε : Real, 0 < ε ∧
      (fun q => inner Real (M.v : E3) (g q)) ⁻¹'
        Icc (inner Real (M.v : E3) (g p) - ε) (inner Real (M.v : E3) (g p) + ε) ⊆
          interior P.core ∧
      {q | inner Real (M.v : E3) (g q) ∈
          Icc (inner Real (M.v : E3) (g p) - ε) (inner Real (M.v : E3) (g p) + ε) ∧
        mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real (M.v : E3) (g y)) q = 0} = {p} := by
  have auI : inner Real (M.v : E3) (g p) ∈
      ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
        {q | mfderiv (𝓡 2) 𝓘(Real, Real)
          (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) :=
    ⟨p, (P.gO3 p hp).symm.trans hc, (P.eZg hp).symm⟩
  obtain ⟨ε, hε, sW⟩ := P.zXg adJ hP auI
  refine ⟨ε, hε, sW, ?_⟩
  ext q
  constructor
  · rintro ⟨bGH, de0⟩
    exact mem_singleton_iff.mpr ((M.f39 hg P)
      ⟨interior_subset (sW bGH), de0⟩ ⟨hp, hc⟩)
  · rintro rfl
    exact ⟨⟨by linarith, by linarith⟩, hc⟩
theorem j8M :
    {q | inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p)} ⊆ interior P.core := by
  obtain ⟨ε, hε, sW, _⟩ := M.qAC hg P hP adJ hp hc
  intro q hq
  apply sW
  change inner Real (M.v : E3) (g q) ∈ Icc _ _
  rw [hq]
  exact ⟨by linarith, by linarith⟩
theorem zXd
    {q : S2} (a9a : inner Real (M.v : E3) (g q) = inner Real (M.v : E3) (g p))
    (de0 : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun y => inner Real (M.v : E3) (g y)) q = 0) : q = p :=
  (M.f39 hg P)
    ⟨interior_subset (M.j8M hg P hP adJ hp hc a9a),
      de0⟩ ⟨hp, hc⟩
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
variable {v : E3} {g : S2 -> E3} {B : Set Real}
theorem zWe
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (hg : Continuous g)
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (F : Qa (S1 × Real) S2)
    {a b δ : Real} (hab : a < b) (hδ : 0 < δ)
    (hFs : F.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) ->
      inner Real v (g (F (q, t))) = t)
    (efl : C = F '' (univ ×ˢ Icc a b))
    (D E : adw v g B) (hD : D ∈ L) (hE : E ∈ L)
    (hDa : D.center = a) (hEb : E.center = b) :
    D.scale < 0 ∧ 0 < E.scale := by
  let H : S2 -> Real := fun p => inner Real v (g p)
  have hH : Continuous H := (innerSL Real v).continuous.comp hg
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr zero_le_one
  have sW : Icc a b ⊆ Ioo (a - δ) (b + δ) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have htarget : C ⊆ F.target := by
    rw [efl]
    rintro p ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    exact F.map_source (hFs ▸ ⟨mem_univ q, sW ht⟩)
  have hmem (p : S2) (hp : p ∈ F.target) (hh : H p ∈ Icc a b) : p ∈ C := by
    have hs := F.map_target hp
    have ht := ju (F.symm p).1 (F.symm p).2 (hFs ▸ hs).2
    rw [F.right_inv hp] at ht
    rw [efl]
    exact ⟨F.symm p, ⟨mem_univ _, ht ▸ hh⟩, F.right_inv hp⟩
  have fq (A : adw v g B) (hA : A ∈ L) :
      A.chart x ∈ C :=
    ((dr8 L hpair lP A hA).superset
      (mem_image_of_mem _ hx)).1
  have hclosure (A : adw v g B) :
      A.chart x ∈ closure (A.chart '' ball (0 : E2) 1) := by
    rw [bBe.cnm zero_lt_one A.chart A.source]
    exact mem_image_of_mem _ (sphere_subset_closedBall hx)
  have hdisjoint (A : adw v g B) (hA : A ∈ L)
      {p : S2} (hp : p ∈ A.chart '' ball (0 : E2) 1) : p ∉ C := by
    rw [lP]
    exact fun hn => hn (mem_iUnion_of_mem A (mem_iUnion_of_mem hA hp))
  constructor
  · by_contra hneg
    have hs : 0 < D.scale := lt_of_le_of_ne (le_of_not_gt hneg) D.aIq.symm
    let U : Set S2 := F.target ∩ H ⁻¹' Iio b
    have hU : IsOpen U := F.open_target.inter (hH.isOpen_preimage _ isOpen_Iio)
    have hpU : D.chart x ∈ U := by
      refine ⟨htarget (fq D hD), ?_⟩
      change H (D.chart x) < b
      have hh := D.cv4 (D.chart x) (mem_image_of_mem _ hx)
      change H (D.chart x) = D.center at hh
      rw [hh, hDa]
      exact hab
    obtain ⟨p, hpU, hpD⟩ := mem_closure_iff.mp (hclosure D) U hU hpU
    have hpH := mul_pos (D.f4a hpD) hs
    rw [div_mul_cancel₀ _ D.aIq] at hpH
    have hpa : a < H p := by change 0 < H p - D.center at hpH; rw [hDa] at hpH; linarith
    exact hdisjoint D hD hpD (hmem p hpU.1 ⟨hpa.le, hpU.2.le⟩)
  · by_contra hpos
    have hs : E.scale < 0 := lt_of_le_of_ne (le_of_not_gt hpos) E.aIq
    let U : Set S2 := F.target ∩ H ⁻¹' Ioi a
    have hU : IsOpen U := F.open_target.inter (hH.isOpen_preimage _ isOpen_Ioi)
    have hpU : E.chart x ∈ U := by
      refine ⟨htarget (fq E hE), ?_⟩
      change a < H (E.chart x)
      have hh := E.cv4 (E.chart x) (mem_image_of_mem _ hx)
      change H (E.chart x) = E.center at hh
      rw [hh, hEb]
      exact hab
    obtain ⟨p, hpU, hpE⟩ := mem_closure_iff.mp (hclosure E) U hU hpU
    have hpH := mul_neg_of_pos_of_neg (E.f4a hpE) hs
    rw [div_mul_cancel₀ _ E.aIq] at hpH
    have hpb : H p < b := by change H p - E.center < 0 at hpH; rw [hEb] at hpH; linarith
    exact hdisjoint E hE hpE (hmem p hpU.1 ⟨hpU.2.le, hpb.le⟩)
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.aAp
open Poincare.Geometry.Euclidean
private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev E3 := EuclideanSpace Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 -> E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zT4 {u : Real} (hu : 0 < u) (hus : u ≤ S.s) :
    ∃ J : Set E3, Qc J ∧
      Disjoint J ((fun p => S.D (f p)) '' (S.apw '' closedBall 0 1)) ∧
      ∃ H : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ J, H y = y) ∧
        (∀ y ∈ (fun p => S.D (f p)) '' (S.apw '' closedBall 0 1), H y = y) ∧
        H '' range S.ay8 =
          (agE S.avY (c - S.a) (-u) (neg_ne_zero.mpr hu.ne') S.A ''
            ah3 v) ∪
          {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
            (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
          ((fun p => S.D (f p)) '' (S.apw '' closedBall 0 1)) := by
  let P := (fun p => S.D (f p)) '' (S.apw '' closedBall 0 1)
  have hP : IsClosed P :=
    (((isCompact_closedBall (0 : E2) 1).image_of_continuousOn
      (S.apw.continuousOn.mono S.cDj)).image
      S.ezZ.contMDiff.continuous).isClosed
  have kO (q : Hemisphere.Plane v) (hq : ‖q‖ ≤ 1)
      (z : Real) (hz : z ∈ Icc (1 / 4 : Real) 2) (t : Real) (ht : t ∈ Icc (0 : Real) 1) :
      (c + S.a + (-S.s) * ((1 - t) * z + t * (2 * S.a / S.s + (u / S.s) * z))) • v +
        (S.A q : E3) ∉ P := by
    let h := c + S.a + (-S.s) * ((1 - t) * z + t * (2 * S.a / S.s + (u / S.s) * z))
    have heq : h = (1 - t) * (c + S.a - S.s * z) + t * (c - S.a - u * z) := by
      dsimp [h]
      field_simp [S.s_pos.ne']
      ring
    have hzero : c + S.a - S.s * z ∈ Ico (c - 2 * S.a) (c + S.a) := by
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hz.2 S.s_pos.le, S.ccG, S.a_pos]
      · nlinarith [S.s_pos, hz.1]
    have hone : c - S.a - u * z ∈ Ico (c - 2 * S.a) (c + S.a) := by
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hz.2 hu.le, S.ccG, S.a_pos]
      · nlinarith [mul_nonneg hu.le (show 0 ≤ z by linarith [hz.1]), S.a_pos]
    have hbound : h ∈ Ico (c - 2 * S.a) (c + S.a) := by
      rw [heq]
      exact (convex_Ico (c - 2 * S.a) (c + S.a)) hzero hone
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hh : inner Real v (h • v + (S.A q : E3)) = h := by
      simp [inner_add_right, inner_smul_right, S.avY,
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (S.A q).property]
    apply S.zUt
    · rw [hh]
      exact abs_le.mpr ⟨by linarith [hbound.1], by linarith [hbound.2, S.a_pos]⟩
    · have hp : (Hemisphere.Plane v).orthogonalProjectionOnto
          (h • v + (S.A q : E3)) = S.A q := by simp [Hemisphere.Plane]
      rw [hp]
      exact mem_image_of_mem S.A (mem_closedBall_zero_iff.mpr hq)
    · rw [hh]
      exact hbound.2
  obtain ⟨J, hJ, hJP, H, hfix, ec1, hcap⟩ := Reverse.qzJ S.avY
    (c + S.a) (-S.s) (neg_ne_zero.mpr S.s_pos.ne') S.A
    (d := 2 * S.a / S.s) (k := u / S.s)
    (div_nonneg (by linarith [S.a_pos]) S.s_pos.le) (div_pos hu S.s_pos) P hP kO
  have hb : c + S.a + -S.s * (2 * S.a / S.s) = c - S.a := by field_simp [S.s_pos.ne']; ring
  have hs : -S.s * (u / S.s) = -u := by field_simp [S.s_pos.ne']
  have aAA : {y : E3 | (inner Real v y - (c + S.a)) / (-S.s) ∈ Icc 0 (2 * S.a / S.s) ∧
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} =
      {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} := by
    ext y
    have hn : (inner Real v y - (c + S.a)) / (-S.s) = (c + S.a - inner Real v y) / S.s := by ring
    simp only [mem_ofPred_eq, hn]
    apply and_congr_left
    intro _
    constructor
    · intro h
      have h0 := (le_div_iff₀ S.s_pos).mp h.1
      have h1 := (div_le_div_iff_of_pos_right S.s_pos).mp h.2
      exact ⟨by linarith, by linarith⟩
    · intro h
      exact ⟨(le_div_iff₀ S.s_pos).mpr (by linarith [h.2]),
        (div_le_div_iff_of_pos_right S.s_pos).mpr (by linarith [h.1])⟩
  simp only [hb, hs, aAA] at hcap
  have hg : S.aKs '' closedBall (0 : E2) 1 =
      agE S.avY (c + S.a) (-S.s) (neg_ne_zero.mpr S.s_pos.ne') S.A ''
        ah3 v := S.frc
  have hret : H '' P = P := by
    calc
      H '' P = id '' P := image_congr ec1
      _ = P := image_id _
  refine ⟨J, hJ, hJP, H, hfix, ec1, ?_⟩
  rw [S.ez3, image_union, hg, hcap]
  exact congrArg (fun T : Set E3 => _ ∪ T) hret
end Poincare.Manifold.kG.aAp
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology
open PoincareMT.aY.dO
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
set_option maxHeartbeats 800000 in
theorem acyc
    (J B K : SimplicialComplex ℝ V3) (c : V3 ≃L[ℝ] C3)
    (hK : K.faces.Finite) (hKB : K ≤ B)
    (ciH : ∀ face ∈ K.faces, face.card ≤ 2)
    (a0F : K.space = B.space ∩ {z | (c z).1.1 = 0})
    (aeu : ∀ v ∈ K.vertices, (c v).2 ≠ 0)
    (iQ5 : ∀ z ∈ B.space, 0 ≤ (c z).1.1)
    (k9 : ∀ edge ∈ K.faces, edge.card = 2 → ∀ z,
      z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)) →
      z ∈ interior J.space →
      ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
        (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
        ∀ O : Set V3, IsOpen O → z ∈ O →
          ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∩ interior J.space ∧
            ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3))
    {z : V3} (hzK : z ∈ K.space) (hzJ : z ∈ interior J.space) (hz0 : (c z).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ (A : V3 ≃ᴬ[ℝ] C3) (N : Set V3), IsOpen N ∧ z ∈ N ∧
      N ⊆ O ∩ interior J.space ∧ A z = 0 ∧
      (∀ x, (A x).1.2 = (c x).1.1) ∧ (∀ x, (A x).2 = (c x).2) ∧
      ∀ x ∈ N, x ∈ B.space ↔ 0 ≤ (c x).1.1 ∧ (A x).1.1 = 0 := by
  classical
  let height : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hzh : height z = 0 := (a0F.subset hzK).2
  have hze : ell z = 0 := hz0
  obtain ⟨edge, u6, e2k⟩ := K.aYl hK hzK
  have he2 : edge.card = 2 := by
    have hlo := Finset.card_pos.mpr (K.nonempty_of_mem_faces u6)
    have hhi := ciH edge u6
    by_contra hn
    have hone : edge.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    have hzv : z = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset e2k
    exact aeu v u6 (hzv ▸ hz0)
  obtain ⟨face, n8, hef, hf3, _hexhaust, acP⟩ :=
    k9 edge u6 he2 z e2k hzJ
  obtain ⟨u, v, _huv, b3p, hu, hv⟩ :
      ∃ u v : V3, u ≠ v ∧ edge = {u, v} ∧ ell u < 0 ∧ 0 < ell v := by
    obtain ⟨u, v, huv, b3p⟩ := Finset.card_eq_two.mp he2
    have huK : u ∈ K.vertices := K.ala u6
      (b3p.symm ▸ Finset.mem_insert_self _ _)
    have hvK : v ∈ K.vertices := K.ala u6
      (b3p.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨wt, hwt, _, hval⟩ :=
      (K.indep u6).e0Y e2k
    have hwu := hwt u (b3p.symm ▸ Finset.mem_insert_self _ _)
    have hwv := hwt v (b3p.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have bqz : wt u * ell u + wt v * ell v = 0 := by
      simpa only [b3p, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul, hze]
        using congrArg ell hval
    rcases lt_or_gt_of_ne (show ell u ≠ 0 from aeu u huK) with hu | hu
    · have hv : 0 < ell v := by
        by_contra hn
        have h₁ := mul_neg_of_pos_of_neg hwu hu
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hwv.le (not_lt.mp hn)
        linarith
      exact ⟨u, v, huv, b3p, hu, hv⟩
    · have hv : ell v < 0 := by
        by_contra hn
        have h₁ := mul_pos hwu hu
        have h₂ := mul_nonneg hwv.le (not_lt.mp hn)
        linarith
      exact ⟨v, u, huv.symm, b3p.trans (Finset.pair_comm _ _), hv, hu⟩
  have hue : u ∈ edge := b3p.symm ▸ Finset.mem_insert_self _ _
  have hve : v ∈ edge := b3p.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huf : u ∈ face := hef hue
  have hvf : v ∈ face := hef hve
  have huh : height u = 0 := (a0F.subset (K.subset_space u6 hue)).2
  have hvh : height v = 0 := (a0F.subset (K.subset_space u6 hve)).2
  obtain ⟨w₃, _hw₃e, f8r⟩ := Finset.exists_eq_insert_iff.mpr ⟨hef, by omega⟩
  have iQ6 : w₃ ∈ face := f8r ▸ Finset.mem_insert_self _ _
  have ehl : 0 < height w₃ := by
    have hnonneg := iQ5 w₃ (B.subset_space n8 iQ6)
    apply lt_of_le_of_ne hnonneg
    intro heq
    have dYJ : convexHull ℝ (face : Set V3) ⊆ {x | height x = 0} := by
      apply convexHull_min ?_ ((convex_singleton (0 : ℝ)).linear_preimage height.toLinearMap)
      intro x hx
      rw [← f8r, b3p] at hx
      change x ∈ (insert w₃ ({u, v} : Finset V3)) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact heq.symm
      · exact huh
      · exact hvh
    have hne : (convexHull ℝ (face : Set V3)).Nonempty :=
      convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces n8).to_set
    obtain ⟨x, hx⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
    have hxK : x ∈ K.space := a0F.symm.subset
      ⟨B.convexHull_subset_space n8 (intrinsicInterior_subset hx),
        dYJ (intrinsicInterior_subset hx)⟩
    obtain ⟨other, abZ, bcD⟩ := mem_space_iff.mp hxK
    have hsub := B.aIr n8 (hKB abZ) hx bcD
    have hlo := Finset.card_le_card hsub
    have hhi := ciH other abZ
    omega
  let plane := affineSpan ℝ (face : Set V3)
  have eho : z ∈ plane := convexHull_subset_affineSpan (s := (face : Set V3))
    (convexHull_mono hef (intrinsicInterior_subset e2k))
  have ehp : u ∈ plane := subset_affineSpan ℝ _ huf
  have iOn : v ∈ plane := subset_affineSpan ℝ _ hvf
  have eB7 : w₃ ∈ plane := subset_affineSpan ℝ _ iQ6
  have hdim : Module.finrank ℝ plane.direction = 2 :=
    B.bzb n8 hf3
  obtain ⟨F, avB, f8s, cVo⟩ := plane.eBV
    (by simp) hdim ell.toLinearMap.toAffineMap
    ⟨u, ehp, z, eho, by change ell u ≠ ell z; rw [hze]; exact hu.ne⟩ eho
  have csZ (x : C3) : ell (F x) = x.1.1 := by
    have h := f8s x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hze, zero_add] using h
  let cc6 : C3 →ₗ[ℝ] ℝ := height.toLinearMap.comp F.toAffineEquiv.linear.toLinearMap
  have cCZ (x : C3) : cc6 x = height (F x) := by
    have hlin := F.toAffineEquiv.toAffineMap.linearMap_vsub x 0
    change F.toAffineEquiv.linear (x - 0) = F x - F 0 at hlin
    rw [sub_zero, avB] at hlin
    change height (F.toAffineEquiv.linear x) = height (F x)
    rw [hlin, map_sub, hzh, sub_zero]
  let α := cc6 ((1, 0), 0)
  let β := cc6 ((0, 1), 0)
  let γ := cc6 ((0, 0), 1)
  have aj7 (x : C3) : cc6 x = α * x.1.1 + β * x.1.2 + γ * x.2 := by
    have hx : x = x.1.1 • (((1, 0), 0) : C3) +
        x.1.2 • (((0, 1), 0) : C3) + x.2 • (((0, 0), 1) : C3) := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change x.1.1 * α + x.1.2 * β + x.2 * γ = _
    ring
  have mPQ : (F.symm u).2 = 0 := (cVo _).mp (by simpa using ehp)
  have mPR : (F.symm w₃).2 = 0 := (cVo _).mp (by simpa using eB7)
  have mPS : (F.symm u).1.1 = ell u := by simpa using (csZ (F.symm u)).symm
  have hβ : β ≠ 0 := by
    intro hb₀
    have hu₀ : cc6 (F.symm u) = 0 := by rw [cCZ, F.apply_symm_apply, huh]
    have hαu : α * ell u = 0 := by
      simpa only [aj7, hb₀, mPQ, mPS, zero_mul, mul_zero, add_zero] using hu₀
    have hα : α = 0 := (mul_eq_zero.mp hαu).resolve_right hu.ne
    have hw₀ : height w₃ = 0 := calc
      height w₃ = cc6 (F.symm w₃) := by
        rw [cCZ, F.apply_symm_apply]
      _ = 0 := by rw [aj7, hα, hb₀, mPR]; ring
    exact ehl.ne' hw₀
  let X := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let L := (Z.prod cc6).prod X
  let eL : C3 ≃ₗ[ℝ] C3 :=
    { L with
      invFun := fun x => ((x.2, (x.1.2 - α * x.2 - γ * x.1.1) / β), x.1.1)
      left_inv := by
        intro x
        change ((x.1.1, (cc6 x - α * x.1.1 - γ * x.2) / β), x.2) = x
        rw [aj7]
        ext <;> dsimp
        field_simp [hβ]
        ring
      right_inv := by
        intro x
        change ((x.1.1, cc6 ((x.2,
          (x.1.2 - α * x.2 - γ * x.1.1) / β), x.1.1)), x.2) = x
        rw [aj7]
        ext <;> dsimp
        field_simp [hβ]
        ring }
  let A := F.symm.trans eL.toAffineEquiv.toContinuousAffineEquiv
  have a5e : A z = 0 := by
    change eL (F.symm z) = 0
    rw [← avB, F.symm_apply_apply, map_zero]
  have f8t (x : V3) : (A x).1.1 = 0 ↔ x ∈ plane := by
    change (F.symm x).2 = 0 ↔ x ∈ plane
    simpa only [F.apply_symm_apply] using (cVo (F.symm x)).symm
  have b5H (x : V3) : (A x).1.2 = height x := by
    change cc6 (F.symm x) = height x
    rw [cCZ, F.apply_symm_apply]
  have cEz (x : V3) : (A x).2 = ell x := by
    change (F.symm x).1.1 = ell x
    simpa only [F.apply_symm_apply] using (csZ (F.symm x)).symm
  have hAu : A u = ((0, 0), ell u) :=
    Prod.ext (Prod.ext ((f8t u).mpr ehp) ((b5H u).trans huh)) (cEz u)
  have hAv : A v = ((0, 0), ell v) :=
    Prod.ext (Prod.ext ((f8t v).mpr iOn) ((b5H v).trans hvh)) (cEz v)
  have hAw : A w₃ = ((0, height w₃), ell w₃) :=
    Prod.ext (Prod.ext ((f8t w₃).mpr eB7) (b5H w₃)) (cEz w₃)
  have dXl : A '' convexHull ℝ (face : Set V3) =
      convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v),
        ((0, height w₃), ell w₃)} : Set C3) := by
    change A.toAffineEquiv.toAffineMap '' convexHull ℝ (face : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face : Set V3)) = _
    rw [← f8r, b3p]
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton, hAu, hAv, hAw]
    congr 1
    ext x
    simp [or_comm, or_assoc]
  have b5C : ((0, height w₃) : ℝ × ℝ) ≠ 0 := by
    intro heq
    exact ehl.ne' (congrArg Prod.snd heq)
  obtain ⟨N, hN, dbS, adp⟩ := dXT b5C hu hv (ell w₃)
  obtain ⟨V, hV, hzV, hVO, mPT⟩ := acP O hO hzO
  let N₀ := V ∩ A ⁻¹' N
  have hN₀ : IsOpen N₀ := hV.inter (hN.preimage A.continuous)
  have iQ7 : z ∈ N₀ := ⟨hzV, by change A z ∈ N; rw [a5e]; exact dbS⟩
  have hlocal (x : V3) (hx : x ∈ N₀) :
      x ∈ B.space ↔ 0 ≤ height x ∧ (A x).1.1 = 0 := by
    rw [mPT x hx.1, ← A.injective.mem_set_image, dXl]
    change A x ∈ convexHull ℝ ({(0, ell u), (0, ell v),
      ((0, height w₃), ell w₃)} : Set C3) ↔ _
    rw [adp _ hx.2]
    constructor
    · rintro ⟨u, hu, heq⟩
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      refine ⟨?_, ?_⟩
      · rw [← b5H x, hs]
        exact mul_nonneg hu ehl.le
      · simpa using hf
    · rintro ⟨hh, hx0⟩
      refine ⟨height x / height w₃, div_nonneg hh ehl.le, ?_⟩
      apply Prod.ext
      · simpa using hx0
      · change (A x).1.2 = height x / height w₃ * height w₃
        rw [b5H, div_mul_cancel₀ _ ehl.ne']
  exact ⟨A, N₀, hN₀, iQ7, fun _ hx => hVO hx.1, a5e, b5H, cEz, hlocal⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry Module
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem acr5
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (Source : SimplicialComplex ℝ (ℝ × ℝ)) (axH : Source.faces.Finite)
    {f : (ℝ × ℝ) → X} (hf₀ : e5 e f Source.space)
    (hfi : InjOn f Source.space) (hfS : f '' Source.space = S)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgc : ContinuousOn g K.space)
    (hgi : InjOn g K.space) (hSV : Disjoint S (g '' K.vertices))
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (alO : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      (S ∩ (g '' convexHull ℝ (a : Set E))).Finite)
    (k9 : ∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
      apP e S K g a)
    (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (hinterior : ∀ x ∈ Source.space, f x ∈ Q.source → x ∈ interior Source.space)
    (A : E →ᴬ[ℝ] V3) (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    {D : Set X} (hD : IsClosed D) (hSD : Disjoint S D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J P P₀ : SimplicialComplex ℝ V3)
      (H : aCl J.space P₀.space ε)
      (M G : SimplicialComplex ℝ V3) (dQ : X ≃ₜ X) (W : Set X),
      J.faces.Finite ∧ Convex ℝ J.space ∧
      convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space ∧ J.space ⊆ Q.target ∧
      P.faces.Finite ∧ P.space = Q '' (S ∩ Q.source) ∩ J.space ∧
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
      Q.symm '' G.space = dQ '' S ∩ (g '' convexHull ℝ (s : Set E)) ∧
      (∀ x ∈ Q.target, dQ (Q.symm x) = Q.symm (H.map 1 x)) ∧
      EqOn dQ id (Q.symm '' J.space)ᶜ ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz V3) ∧
      (∀ x ∈ J.space, Q.symm x ∈ dQ '' S ↔ x ∈ M.space) ∧
      IsOpen W ∧ D ⊆ W ∧
      (∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
        g '' convexHull ℝ (a : Set E) ⊆ W) ∧
      EqOn dQ id W ∧ dQ '' S ∩ W = S ∩ W ∧
      (∀ a ∈ K.faces, a ⊆ s → a.card = 2 →
        apP e (dQ '' S) K g a) ∧
      (∀ w (hwG : w ∈ G.vertices),
        w ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet ⟨w, hwG⟩).ncard = 2) ∧
      ∀ w ∈ M.space ∩ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))),
        ∀ O : Set V3, IsOpen O → w ∈ O →
          ∃ B : Qa V3 ((ℝ × ℝ) × ℝ),
            w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
            k7 B B.source ∧
            k7 B.symm B.target ∧
            (∀ x ∈ B.source, x ∈ M.space ↔ (B x).2 = 0) ∧
            ∀ x ∈ B.source,
              x ∈ convexHull ℝ (A '' (s : Set E)) ↔ (B x).1.1 = 0 := by
  classical
  obtain ⟨t, T, J, P, Z, Ω, L, bAn, ht3, hT, ht, hTs, hJ, hcv, hTJ, hJQ,
      hP, hPs, hPc, hPv, hPe, b9l, hZ, cW, hcover, _, bUD,
      hΩ, _, hZΩ, l7⟩ :=
    acrd Source axH hf₀ hfS K g hgi hSV hs hs3
      alO k9
      Q hQ A hmap hA
  have dun : P.space = Q '' (f '' Source.space ∩ Q.source) ∩ J.space := by
    rw [hfS]; exact hPs
  have rAd (x : ℝ × ℝ) (hx : x ∈ Source.space) (hxQ : f x ∈ Q.source)
      (_ : Q (f x) ∈ interior J.space) : x ∈ interior Source.space :=
    hinterior x hx hxQ
  have a5d (w : V3) (hw : w ∈ P.space) (hwJ : w ∈ interior J.space) :
      ∃ d q : Set V3, c8 (Fin 2 → ℝ) d q ∧ d ⊆ P.space ∧
        w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)) := by
    obtain ⟨d, q, hd, hdP, hwd, hopen⟩ :=
      hf₀.rAb Source axH hfi Q hQ J P hJ hJQ hP dun
        rAd hw hwJ
    exact ⟨d, q, hd.blH (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm,
      hdP, hwd, hopen⟩
  have hPJ : P.space ⊆ J.space := by rw [hPs]; exact inter_subset_right
  have hlocal : ∀ x ∈ J.space, Q.symm x ∈ S ↔ x ∈ P.space := by
    intro x hxJ
    rw [hPs]
    constructor
    · intro hx
      exact ⟨⟨Q.symm x, ⟨hx, Q.map_target (hJQ hxJ)⟩,
        Q.right_inv (hJQ hxJ)⟩, hxJ⟩
    · rintro ⟨⟨y, hy, rfl⟩, _⟩
      simpa only [Q.left_inv hy.2] using hy.1
  have fq : intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E))) ⊆ Z := by
    intro x hx
    have hxt : x ∈ intrinsicFrontier ℝ (convexHull ℝ (t : Set V3)) := by
      simpa only [bAn, Finset.coe_image] using hx
    obtain ⟨v, hv, hxv⟩ := (T.indep ht).bYE
      (T.nonempty_of_mem_faces ht) x |>.mp hxt
    have hcard : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, ht3]
    have n8 : t.erase v ∈ T.faces := T.down_closed ht (Finset.erase_subset _ _)
      (Finset.card_pos.mp (by omega))
    rw [b9l]
    exact Or.inl (mem_iUnion₂.mpr ⟨t.erase v, n8, mem_iUnion.mpr ⟨hcard, hxv⟩⟩)
  obtain ⟨C, hC, hZC, dA3, mFA, e0H⟩ :=
    qOO K hK g hgc hgi hs hs3
      Q A hmap hA J hJ hJQ hZ cW fq
  have iNq {x : V3} (hxC : x ∈ C) (hxt : x ∈ convexHull ℝ (t : Set V3)) : x ∈ Z := by
    have hxt' : x ∈ convexHull ℝ (A '' (s : Set E)) := by
      simpa only [bAn, Finset.coe_image] using hxt
    exact (e0H.subset ⟨hxC, hxt'⟩).1
  have aJM : ∀ x ∈ P.space ∩ C ∩ convexHull ℝ (t : Set V3),
      ∃ U : Set V3, IsOpen U ∧ x ∈ U ∧
        ∃ B : Finset (AffineSubspace ℝ V3),
          (∀ L ∈ B, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set V3) ∩ U, ∃ L ∈ B, y ∈ L :=
    fun x hx => hcover x ⟨⟨hx.1.1, iNq hx.1.2 hx.2⟩, hx.2⟩
  have hCΩ : P.space ∩ C ∩ convexHull ℝ (t : Set V3) ⊆ Ω :=
    fun x hx => hZΩ ⟨⟨hx.1.1, iNq hx.1.2 hx.2⟩, hx.2⟩
  obtain ⟨P₀, H, M, G, dQ, W₀, W₁, hP₀, aGq, hM, hMs, hMJ, hMc,
      hG, hGs, hGc, hW₀, gQY, bYJ, _, _, _, hpos, fsV, dHN, _,
      b28, bYB, ciI, hW₁, mFB, mFC, _, hdegree, ajv⟩ :=
    qMO e he Q hQ J P T hJ hP hT
      hcv hPJ hJQ hPc hPv hPe ht ht3 (by rw [← hTs]; exact hTJ)
      S hlocal hD hSD hC dA3 aJM hΩ hCΩ L bUD
      a5d
      l7 hε
  have dH0 : convexHull ℝ (t : Set V3) = convexHull ℝ (A '' (s : Set E)) := by
    rw [bAn, Finset.coe_image]
  have adp : convexHull ℝ (A '' (s : Set E)) =
      (Q ∘ g) '' convexHull ℝ (s : Set E) :=
    (A.toAffineMap.image_convexHull _).symm.trans (image_congr hA).symm
  have dtf : convexHull ℝ (A '' (s : Set E)) ⊆ interior J.space := by
    rw [← dH0, ← hTs]
    exact hTJ
  have hGs' : G.space = M.space ∩ convexHull ℝ (A '' (s : Set E)) := by
    rw [hGs, dH0]
  have hpos' : ∀ a ∈ M.faces,
      convexHull ℝ (a : Set V3) ⊆ P₀.space ∨
        affineSpan ℝ ((a : Set V3) ∪ A '' (s : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
            (convexHull ℝ (A '' (s : Set E))) := by
    simpa only [bAn, Finset.coe_image] using hpos
  have aar : Q.symm '' G.space = dQ '' S ∩ (g '' convexHull ℝ (s : Set E)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxM, hxt⟩ := hGs'.subset hx
      obtain ⟨z, hz, hzx⟩ := adp.subset hxt
      have hsymm : Q.symm x = g z := by
        rw [← hzx]
        exact Q.left_inv (hmap hz)
      exact ⟨(ciI x (hMJ hxM)).mpr hxM, ⟨z, hz, hsymm.symm⟩⟩
    · rintro ⟨hyS, z, hz, rfl⟩
      have hzt : Q (g z) ∈ convexHull ℝ (A '' (s : Set E)) :=
        adp.symm.subset ⟨z, hz, rfl⟩
      have hzJ := interior_subset (dtf hzt)
      refine ⟨Q (g z), hGs'.symm.subset ⟨?_, hzt⟩, Q.left_inv (hmap hz)⟩
      exact (ciI _ hzJ).mp (by simpa only [Q.left_inv (hmap hz)] using hyS)
  let W := (W₁ ∪ (Q.source ∩ Q ⁻¹' W₀)) ∪ (Q.symm '' J.space)ᶜ
  have mFD : IsClosed (Q.symm '' J.space) :=
    ((J.adC hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)).isClosed
  have hW : IsOpen W := (hW₁.union (Q.isOpen_inter_preimage hW₀)).union mFD.isOpen_compl
  have cD1 : EqOn dQ id W := by
    intro y hy
    rcases hy with (hy | ⟨hyQ, iMt⟩) | aoF
    · exact mFC hy
    · have h := fsV (Q y) (Q.map_source hyQ)
      simpa only [Q.left_inv hyQ, bYJ 1 iMt, id_eq] using h
    · exact dHN aoF
  have heW : ∀ a ∈ K.faces, a.card ≤ 3 → a ≠ s →
      g '' convexHull ℝ (a : Set E) ⊆ W := by
    intro a ha ha3 hne y hy
    by_cases hyJ : y ∈ Q.symm '' J.space
    · obtain ⟨x, hxJ, rfl⟩ := hyJ
      refine Or.inl (Or.inr ⟨Q.map_target (hJQ hxJ), ?_⟩)
      change Q (Q.symm x) ∈ W₀
      rw [Q.right_inv (hJQ hxJ)]
      exact gQY (mFA ⟨hxJ, mem_iUnion₂.mpr ⟨a, ha, mem_iUnion.mpr ⟨ha3, mem_iUnion.mpr ⟨hne, hy⟩⟩⟩⟩)
    · exact Or.inr hyJ
  refine ⟨J, P, P₀, H, M, G, dQ, W, hJ, hcv, dtf, hJQ, hP, hPs,
    hP₀, aGq, hM, hMs, hMJ, hMc, hpos', hG, hGs', hGc, aar, fsV,
    dHN, b28, bYB, ciI, hW, mFB.trans (subset_union_left.trans subset_union_left),
    heW, cD1, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hxW⟩
      have hyx' : y = x := dQ.injective (hyx.trans (cD1 hxW).symm)
      exact ⟨hyx' ▸ hy, hxW⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨⟨x, hx, cD1 hxW⟩, hxW⟩
  · intro a ha has ha2
    apply (k9 a ha has ha2).eBn dQ hW.isClosed_compl
    · exact disjoint_left.mpr (fun x hx biI => hx (heW a ha (by omega) (fun h => by rw [h, hs3] at ha2; omega) biI))
    · simpa only [compl_compl] using cD1
  · simpa only [dH0] using hdegree
  · rintro w ⟨hwM, hwt⟩ O hO hwO
    have egk : w ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set V3)) := by
      simpa only [dH0] using hwt
    obtain ⟨d, rim, hd, hdM, hwd, hopen⟩ :=
      hf₀.acrZ Source axH hfi Q hQ J P M hJ hJQ hP dun
        rAd H hMs hwM
        (dtf (intrinsicInterior_subset hwt))
    have h := J.qOP M G hJ hM hMJ hMc hG hGc hGs
      (by rw [dH0]; exact dtf) L bUD hwM egk
      (fun hwG => hdegree w hwG egk) hd hdM hwd hopen
      (ajv w ⟨hwM, egk⟩).1 (ajv w ⟨hwM, egk⟩).2 hO hwO
    simpa only [dH0] using h
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
private noncomputable def eEK {X : Type*} [Qb X]
    {x y : X} (k : Path x y) (t : unitInterval) : Path (k t) y :=
  (k.truncate (t : ℝ) 1).cast (by simp [min_eq_left t.property.2]) (by simp)
private theorem rw2 {X : Type*} [Qb X]
    {x y : X} (k : Path x y) :
    Continuous (fun z : unitInterval × unitInterval => eEK k z.1 z.2) := by
  exact k.truncate_continuous_family.comp
    (show Continuous (fun z : unitInterval × unitInterval => ((z.1 : ℝ), (1 : ℝ), z.2)) by
      fun_prop)
private theorem aciv {X : Type*} [Qb X]
    {x y : X} (k : Path x y) :
    eEK k 0 = k.cast k.source rfl := by
  ext s
  simp [eEK, Path.truncate_zero_one]
private theorem aciw {X : Type*} [Qb X]
    {x y : X} (k : Path x y) :
    eEK k 1 = (Path.refl y).cast k.target rfl := by
  ext s
  simp [eEK]
theorem acix
    {X : Type*} [Qb X] {x y : X}
    (alpha : Path x x) (beta : Path y y) (k : Path x y)
    (h : alpha.Homotopic (k.trans (beta.trans k.symm))) :
    Nonempty (ContinuousMap.HomotopyWith alpha.toContinuousMap beta.toContinuousMap
      (fun f => f 0 = f 1)) := by
  obtain ⟨H⟩ := h
  let H₀ : ContinuousMap.HomotopyWith alpha.toContinuousMap
      (k.trans (beta.trans k.symm)).toContinuousMap (fun f => f 0 = f 1) :=
    { H.toHomotopy with prop' := fun t => (H.source t).trans (H.target t).symm }
  let loops (t : unitInterval) : Path (k t) (k t) :=
    (eEK k t).trans (beta.trans (eEK k t).symm)
  have hc : Continuous (fun z : unitInterval × unitInterval => loops z.1 z.2) := by
    exact Path.trans_continuous_family (eEK k) (rw2 k)
      (fun t => beta.trans (eEK k t).symm)
      (Path.trans_continuous_family (fun _ => beta) (beta.continuous.comp continuous_snd)
        (fun t => (eEK k t).symm)
        (Path.symm_continuous_family _ (rw2 k)))
  let H₁ : ContinuousMap.HomotopyWith
      (k.trans (beta.trans k.symm)).toContinuousMap
      ((Path.refl y).trans (beta.trans (Path.refl y))).toContinuousMap
      (fun f => f 0 = f 1) :=
    { toFun := fun z => loops z.1 z.2
      continuous_toFun := hc
      map_zero_left := by
        intro s
        simp [loops, aciv, Path.trans_apply, Path.symm_apply]
      map_one_left := by
        intro s
        simp [loops, aciw, Path.trans_apply, Path.symm_apply]
      prop' := fun t => (loops t).source.trans (loops t).target.symm }
  obtain ⟨J⟩ := (Path.Homotopic.refl_trans (beta.trans (Path.refl y))).trans
    (Path.Homotopic.trans_refl beta)
  let H₂ : ContinuousMap.HomotopyWith
      ((Path.refl y).trans (beta.trans (Path.refl y))).toContinuousMap
      beta.toContinuousMap (fun f => f 0 = f 1) :=
    { J.toHomotopy with prop' := fun t => (J.source t).trans (J.target t).symm }
  exact ⟨(H₀.trans H₁).trans H₂⟩
end PoincareMT.aY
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
theorem rwH (phi : C(H0, H0))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4 * 16)
    (cW : frontier ((rG phi) ⁻¹'
        AddCircle.nV (4 * 16) a b) =
      (rG phi) ⁻¹' {(a : C0), (b : C0)})
    (G : C(unitInterval × X0, X0))
    (hzero : ∀ y, G (0, y) = q5 phi y)
    (ao2 : ∀ t : unitInterval,
      (fun y => (Q0 (G (t, y))).2) ⁻¹' {(a : C0)} =
        (rG phi) ⁻¹' {(a : C0)} ∧
      (fun y => (Q0 (G (t, y))).2) ⁻¹' {(b : C0)} =
        (rG phi) ⁻¹' {(b : C0)}) :
    let A := AddCircle.nV (4 * 16) a b
    let R := (rG phi) ⁻¹' A
    ∀ t : unitInterval,
      (fun y => (Q0 (G (t, y))).2) ⁻¹' A = R ∧
      (fun y => (Q0 (G (t, y))).2) ⁻¹' interior A = interior R ∧
      (fun y => (Q0 (G (t, y))).2) ⁻¹' (interior A)ᶜ = (interior R)ᶜ := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let q := rG phi
  let A := AddCircle.nV (4 * 16) a b
  let R := q ⁻¹' A
  let P : C(unitInterval × X0, C0) :=
    ⟨fun z => (Q0 (G z)).2, ((Q0).continuous.comp G.continuous).snd⟩
  change ∀ t : unitInterval,
    (fun y => P (t, y)) ⁻¹' A = R ∧
    (fun y => P (t, y)) ⁻¹' interior A = interior R ∧
    (fun y => P (t, y)) ⁻¹' (interior A)ᶜ = (interior R)ᶜ
  have hstart : (fun y => P (0, y)) = q := by
    funext y
    change (Q0 (G (0, y))).2 = q y
    rw [hzero]
    exact bw3 phi y
  have hpair (t : unitInterval) :
      (fun y => P (t, y)) ⁻¹' {(a : C0), (b : C0)} =
        q ⁻¹' {(a : C0), (b : C0)} := by
    simp only [Set.insert_eq, preimage_union]
    exact congrArg₂ (fun U V : Set X0 => U ∪ V) (ao2 t).1 (ao2 t).2
  have fq : frontier A = {(a : C0), (b : C0)} :=
    AddCircle.dJZ (4 * 16) ha hab.le hb
  have f76 (t : unitInterval) :
      (fun y => P (t, y)) ⁻¹' frontier A =
        (fun y => P (0, y)) ⁻¹' frontier A := by
    rw [fq]
    exact (hpair t).trans (hpair 0).symm
  intro t
  have hclosed : (fun y => P (t, y)) ⁻¹' A = R := by
    have h := P.acgY
      (AddCircle.br5 (4 * 16) a b).isClosed f76 t
    rw [hstart] at h
    exact h
  have hinterior : (fun y => P (t, y)) ⁻¹' interior A = interior R := by
    calc
      (fun y => P (t, y)) ⁻¹' interior A =
          (fun y => P (t, y)) ⁻¹' A \ (fun y => P (t, y)) ⁻¹' frontier A := by
        rw [← self_sdiff_frontier A, preimage_sdiff]
      _ = R \ frontier R := by rw [hclosed, fq, hpair t, cW]
      _ = interior R := self_sdiff_frontier R
  exact ⟨hclosed, hinterior, by rw [preimage_compl, hinterior]⟩
end PoincareMT.aY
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
theorem roB (P : uY e R j)
    {a p : ℝ} (ha : 0 < a) (o8 : a / 2 < p - a / 2)
    (H : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E) ≃ₜ P.vY)
    (u : E → X)
    (hvalue : ∀ z : (D ×ˢ Icc (a / 2) (p - a / 2) : Set E), u z = (H z : X))
    (jG : ∀ z ∈ D, u (z, a / 2) = P.map (z, 1 / 2))
    (j4 : ∀ z ∈ D, u (z, p - a / 2) = P.map (z, -(1 / 2)))
    {z w : E} (hz : z ∈ D ×ˢ Icc 0 p) (hw : w ∈ D ×ˢ Icc 0 p) :
    P.b78 a p u z = P.b78 a p u w ↔
      z.1 = w.1 ∧ (z.2 = w.2 ∨ (z.2 = 0 ∧ w.2 = p) ∨ (z.2 = p ∧ w.2 = 0)) := by
  have hdiag : z = w →
      z.1 = w.1 ∧ (z.2 = w.2 ∨ (z.2 = 0 ∧ w.2 = p) ∨ (z.2 = p ∧ w.2 = 0)) := by
    rintro rfl
    exact ⟨rfl, Or.inl rfl⟩
  constructor
  · intro heq
    by_cases hzl : z.2 ≤ a / 2
    · have hz0 : z ∈ D ×ˢ Icc 0 (a / 2) := ⟨hz.1, hz.2.1, hzl⟩
      rw [P.d0g a p u hzl] at heq
      by_cases hwl : w.2 ≤ a / 2
      · have hw0 : w ∈ D ×ˢ Icc 0 (a / 2) := ⟨hw.1, hw.2.1, hwl⟩
        rw [P.d0g a p u hwl] at heq
        exact hdiag (P.ach4 ha hz0 hw0 heq)
      · by_cases hwu : p - a / 2 ≤ w.2
        · have hw2 : w ∈ D ×ˢ Icc (p - a / 2) p := ⟨hw.1, hwu, hw.2.2⟩
          rw [P.d0h o8 u hwu] at heq
          obtain ⟨hf, ht, hq⟩ := (P.rwN ha hz0 hw2).mp heq
          exact ⟨hf, Or.inr (Or.inl ⟨ht, hq⟩)⟩
        · have hw1 : w ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
            ⟨hw.1, (not_le.mp hwl).le, (not_le.mp hwu).le⟩
          rw [P.dJ5 ha o8 u jG j4 hw1] at heq
          exact hdiag (P.rwL ha o8 H u hvalue
            jG j4 hz0 hw1 heq)
    · by_cases hzu : p - a / 2 ≤ z.2
      · have hz2 : z ∈ D ×ˢ Icc (p - a / 2) p := ⟨hz.1, hzu, hz.2.2⟩
        rw [P.d0h o8 u hzu] at heq
        by_cases hwl : w.2 ≤ a / 2
        · have hw0 : w ∈ D ×ˢ Icc 0 (a / 2) := ⟨hw.1, hw.2.1, hwl⟩
          rw [P.d0g a p u hwl] at heq
          obtain ⟨hf, ht, hq⟩ := (P.rwN ha hw0 hz2).mp heq.symm
          exact ⟨hf.symm, Or.inr (Or.inr ⟨hq, ht⟩)⟩
        · by_cases hwu : p - a / 2 ≤ w.2
          · have hw2 : w ∈ D ×ˢ Icc (p - a / 2) p := ⟨hw.1, hwu, hw.2.2⟩
            rw [P.d0h o8 u hwu] at heq
            exact hdiag (P.ach5 ha hz2 hw2 heq)
          · have hw1 : w ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
              ⟨hw.1, (not_le.mp hwl).le, (not_le.mp hwu).le⟩
            rw [P.dJ5 ha o8 u jG j4 hw1] at heq
            exact hdiag (P.rwM ha o8 H u hvalue
              jG j4 hz2 hw1 heq)
      · have hz1 : z ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
          ⟨hz.1, (not_le.mp hzl).le, (not_le.mp hzu).le⟩
        rw [P.dJ5 ha o8 u jG j4 hz1] at heq
        by_cases hwl : w.2 ≤ a / 2
        · have hw0 : w ∈ D ×ˢ Icc 0 (a / 2) := ⟨hw.1, hw.2.1, hwl⟩
          rw [P.d0g a p u hwl] at heq
          exact hdiag (P.rwL ha o8 H u hvalue
            jG j4 hw0 hz1 heq.symm).symm
        · by_cases hwu : p - a / 2 ≤ w.2
          · have hw2 : w ∈ D ×ˢ Icc (p - a / 2) p := ⟨hw.1, hwu, hw.2.2⟩
            rw [P.d0h o8 u hwu] at heq
            exact hdiag (P.rwM ha o8 H u hvalue
              jG j4 hw2 hz1 heq.symm).symm
          · have hw1 : w ∈ D ×ˢ Icc (a / 2) (p - a / 2) :=
              ⟨hw.1, (not_le.mp hwl).le, (not_le.mp hwu).le⟩
            rw [P.dJ5 ha o8 u jG j4 hw1] at heq
            exact hdiag (P.ndl H u hvalue hz1 hw1 heq)
  · rintro ⟨hf, ht | ht | ht⟩
    · rw [Prod.ext hf ht]
    · have hz0 : z = (z.1, (0 : ℝ)) := Prod.ext rfl ht.1
      have hwp : w = (w.1, p) := Prod.ext rfl ht.2
      rw [hz0, hwp, (P.iZK ha o8 u z.1 hz.1).1,
        (P.iZK ha o8 u w.1 hw.1).2, hf]
    · have hzp : z = (z.1, p) := Prod.ext rfl ht.1
      have hw0 : w = (w.1, (0 : ℝ)) := Prod.ext rfl ht.2
      rw [hzp, hw0, (P.iZK ha o8 u z.1 hz.1).2,
        (P.iZK ha o8 u w.1 hw.1).1, hf]
end PoincareMT.aY.uY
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
local notation "X" => lY (Fin 2) (Fin 1) L
local notation "R" => p7 (Fin 2) (Fin 1) L
local notation "p" => (4 * (128 : ℝ))
variable {ι : Type*} {e : ι → Qa X V3} {j : V2 → X}
noncomputable def cju (P : uY e R j) (a : ℝ) : E → X := by
  classical
  exact fun z => if z.2 = a / 2 then P.map (z.1, (1 / 2 : ℝ)) else
    if z.2 = p - a / 2 then P.map (z.1, -(1 / 2 : ℝ)) else
      aFE z
theorem eEI (P : uY e R j) (a : ℝ) (z : V2) :
    P.cju a (z, a / 2) = P.map (z, (1 / 2 : ℝ)) := by
  simp [cju]
theorem eEJ (P : uY e R j) {a : ℝ}
    (o8 : a / 2 < p - a / 2) (z : V2) :
    P.cju a (z, p - a / 2) = P.map (z, -(1 / 2 : ℝ)) := by
  simp [cju, ne_of_gt o8]
theorem gdS (P : uY e R j) {a : ℝ}
    (o8 : a / 2 < p - a / 2)
    (hmark : ∀ z ∈ Q, ∀ t ∈ I,
      P.map (z, t) = aFE (z, a * t))
    (z : E) (hz : z.1 ∈ Q) :
    P.cju a z = aFE z := by
  classical
  obtain ⟨aeB, aec⟩ := P.rwk hmark
  by_cases nW : z.2 = a / 2
  · have heq : z = (z.1, a / 2) := Prod.ext rfl nW
    rw [heq, P.eEI]
    exact aeB _ hz
  · by_cases apz : z.2 = p - a / 2
    · have heq : z = (z.1, p - a / 2) := Prod.ext rfl apz
      rw [heq, P.eEJ o8]
      exact aec _ hz
    · simp only [cju, if_neg nW, if_neg apz]
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qa X V3} {R : Set X} {j : V2 → X}
namespace uY
theorem acGE (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    closure P.acw = P.wR := by
  have hUC : P.acw ⊆ P.wR :=
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hC : IsClosed P.wR :=
    (P.brI (by norm_num : (1 / 2 : ℝ) ≤ 1)).isClosed
  have hIC : interior P.wR ⊆ P.acw := by
    change interior (P.map '' (closedBall (0 : V2) 1 ×ˢ
      Icc (-(1 / 2 : ℝ)) (1 / 2))) ⊆ _
    rw [P.nc8 (by norm_num : (1 / 2 : ℝ) < 1) hopen]
    exact image_mono (prod_mono ball_subset_closedBall subset_rfl)
  have hreg : closure (interior P.wR) = P.wR :=
    P.rwm (by norm_num) (by norm_num) hopen
  apply Subset.antisymm (closure_minimal hUC hC)
  rw [← hreg]
  exact closure_mono hIC
theorem ndd (P : uY e R j)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    frontier ((Subtype.val : R → X) ⁻¹' P.vY) =
      (Subtype.val : R → X) ⁻¹' P.agy := by
  have hUR : P.acw ⊆ R := by
    rintro _ ⟨z, hz, rfl⟩
    exact P.inside ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  change frontier ((Subtype.val : R → X) ⁻¹' (R \ P.acw)) = _
  rw [rxV hUR hopen (P.acGE hopen),
    P.b7A]
theorem achx (P : uY e R j)
    (hR : Qc R) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' P.acw)) :
    closure (interior ((Subtype.val : R → X) ⁻¹' P.vY)) =
      (Subtype.val : R → X) ⁻¹' P.vY :=
  kfy (P.a9y hR hopen).1.isClosed
    sdiff_subset (P.ab9m hR he hopen)
end uY
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => closedBall (0 : V3) 1
local notation "Q3" => sphere (0 : V3) 1
theorem adW.kpp
    {X ι : Type*} [Qb X]
    {e : ι → Qa X V3} {D S : Set X}
    (b : adW e D S) : IsConnected {x : D | (x : X) ∈ S} := by
  have hdim : 1 < Module.finrank ℝ V3 := by simp
  have hrank : 1 < Module.rank ℝ V3 := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  let : ConnectedSpace Q3 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hrank (0 : V3) zero_le_one)
  let j : C(Q3, D) :=
    ⟨fun z => b.parametrization ⟨z, sphere_subset_closedBall z.property⟩,
      b.parametrization.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have himage : range j = {x : D | (x : X) ∈ S} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (b.aBy _).mpr z.property
    · intro hx
      change (x : X) ∈ S at hx
      let z : C3 := b.parametrization.symm x
      have hz : (z : V3) ∈ Q3 := (b.aBy z).mp (by
        simpa only [z, b.parametrization.apply_symm_apply] using hx)
      exact ⟨⟨z, hz⟩, b.parametrization.apply_symm_apply x⟩
  rw [← himage]
  exact isConnected_range j.continuous
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "C0" => AddCircle (4 * (16 : ℝ))
local notation "Q0" => afz.trans ahg
private instance cp3 : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
theorem aa8.acav {ι κ : Type*}
    {e : ι → OpenPartialHomeomorph X0 V3}
    {d : κ → OpenPartialHomeomorph X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    {D S : Set X0} (b : adW e D S) (theta : ℝ)
    (zW : ∀ x ∈ S, (Q0 (q5 phi x)).2 = (theta : C0)) :
    let gX := q5 phi
    let u : C(D, X0) := gX.comp ⟨Subtype.val, continuous_subtype_val⟩
    e5 d (cp6 theta ∘ gX ∘ b.map) C3 ∧
      ∃ (l : C(D, ℝ))
        (H : u.HomotopyRel ((cp6 theta).comp u)
          {x : D | (x : X0) ∈ S}),
        (∀ x : D, (l x : C0) = (Q0 (gX x)).2) ∧
        (∀ x : D, (x : X0) ∈ S → l x = theta) ∧
        ∀ (t : unitInterval) (x : D),
          Q0 (H (t, x)) = ((Q0 (gX x)).1,
            (((1 - (t : ℝ)) * l x + (t : ℝ) * theta : ℝ) : C0)) := by
  let : ContractibleSpace D := b.contractibleSpace
  let : LocallyPathConnectedSpace C3 := (convex_closedBall (0 : V3) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace D :=
    b.parametrization.symm.isOpenEmbedding.locallyPathConnectedSpace
  let gX := q5 phi
  let u : C(D, X0) := gX.comp ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(D, C0) := ⟨fun x => (Q0 (u x)).2,
    continuous_snd.comp ((Q0).continuous.comp u.continuous)⟩
  obtain ⟨l, T, hl, hlS, hT⟩ :=
    AddCircle.acaB (4 * 16) f
      b.kpp theta (fun x hx => zW x hx)
  let H : u.HomotopyRel ((cp6 theta).comp u)
      {x : D | (x : X0) ∈ S} := {
    toFun := fun z => (Q0).symm ((Q0 (u z.2)).1, T z)
    continuous_toFun := (Q0).symm.continuous.comp
      ((continuous_fst.comp ((Q0).continuous.comp
        (u.continuous.comp continuous_snd))).prodMk T.continuous_toFun)
    map_zero_left := by
      intro x
      rw [T.apply_zero]
      exact (Q0).symm_apply_apply (u x)
    map_one_left := by
      intro x
      rw [T.apply_one]
      rfl
    prop' := by
      intro t x hx
      change (Q0).symm ((Q0 (u x)).1, T (t, x)) = u x
      rw [T.eq_fst t hx]
      exact (Q0).symm_apply_apply (u x) }
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    (arl : c8 V3 C3 Q3)
  have hbK : e5 e b.map K.space := by
    rw [hKC]
    exact b.afd
  have hg : e5 d (gX ∘ b.map) C3 := by
    simpa only [hKC, gX, Function.comp_def] using
      jw.cWY K hK hbK
  refine ⟨hd.kpI theta hg, l, H, hl, hlS, ?_⟩
  intro t x
  have jU : Q0 (H (t, x)) = ((Q0 (u x)).1, T (t, x)) :=
    (Q0).apply_symm_apply _
  rw [jU, hT]
  rfl
end PoincareMT.aY
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
theorem acB9
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    (marks : Fin 4 → E)
    (hmarks : range marks = ekg K P D k9 B)
    (T : cjz
      (K.aaB.aH1 (aT4 K P hP))
      (K.aaB.bez (aT4 K P hP)) marks)
    (i : Fin 4) :
    ∃ j : Fin 4, ∃ e : C.gap i ≃ₜ T.rim j,
      e.f8 ∧ e.symm.f8 ∧
        ∀ x, (e x : E) = (x : E × (aDK K P D → ℝ)).1 := by
  let S := gZD K P D hD k9 B h labels C i
  have ftJ : S ⊆ c6c K P D hD k9 B h :=
    acCa K P D hD k9 B h labels C i
  have kO : Disjoint S (c6d K P D k9 B h) :=
    ngS K P D hD k9 B h labels C i
  obtain ⟨j, hj, _⟩ := acCb
    K P D hD k9 B h hP hbound hz marks hmarks T
    (acCc K P D hD k9 B h labels C i) ftJ kO
  have hclosure : closure S = C.gap i :=
    acCd K P D hD k9 B h labels C i
  have hclosed : IsClosed (T.rim j) := (T.d0P j).isCompact.isClosed
  have kL : MapsTo Prod.fst (C.gap i) (T.rim j) := by
    have hmap : MapsTo Prod.fst S (T.rim j) := fun x hx ↦ hj ⟨x, hx, rfl⟩
    have hc := hmap.closure_of_continuousOn continuous_fst.continuousOn
    simpa only [hclosure, hclosed.closure_eq] using hc
  have hne : C.cXd i ≠ C.cXe (i + 1) := by
    have hn := C.acCe i
    fin_cases i <;>
      simpa [bNN.c6e, bNN.c6f,
        bNN.cXe, bNN.cXd,
        C.zero, C.one] using hn
  obtain ⟨c, ⟨g, hg, hgc⟩, hc0, hc1⟩ :=
    (C.fyS i).aDH hne
  have ax9 : g '' Icc (0 : ℝ) 1 = C.gap i := by
    apply Subset.antisymm
    · rintro x ⟨t, ht, rfl⟩
      exact (hgc ⟨t, ht⟩) ▸ (c ⟨t, ht⟩).property
    · intro x hx
      refine ⟨c.symm ⟨x, hx⟩, (c.symm ⟨x, hx⟩).property, ?_⟩
      exact (hgc _).symm.trans (congrArg Subtype.val (c.apply_symm_apply ⟨x, hx⟩))
  have hgi : InjOn g (Icc (0 : ℝ) 1) := by
    intro x hx y hy heq
    have he : c ⟨x, hx⟩ = c ⟨y, hy⟩ := Subtype.ext
      ((hgc ⟨x, hx⟩).trans (heq.trans (hgc ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (c.injective he)
  have hg0 : g 0 = C.cXd i := (hgc 0).symm.trans hc0
  have hg1 : g 1 = C.cXe (i + 1) := (hgc 1).symm.trans hc1
  have hgo : g '' Ioo (0 : ℝ) 1 ⊆ S := by
    rintro x ⟨t, ht, rfl⟩
    refine ⟨ax9.subset ⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rintro (heq | heq)
    · have he := hgi (Ioo_subset_Icc_self ht) (by norm_num) (heq.trans hg0.symm)
      exact ht.1.ne' he
    · have he := hgi (Ioo_subset_Icc_self ht) (by norm_num) (heq.trans hg1.symm)
      exact ht.2.ne he
  have hfi : InjOn Prod.fst (g '' Ioo (0 : ℝ) 1) := by
    apply (acCf K P D hD k9 B h
      hbound hz).mono
    intro x hx
    have hs := hgo hx
    exact ⟨i3d K P D hD k9 B h (ftJ hs),
      fun hc ↦ disjoint_left.mp kO hs hc⟩
  have hf : fF Prod.fst (g '' Icc (0 : ℝ) 1) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
      C.fyS i
    exact ⟨J, hJ, hJs.trans ax9.symm, J.wY
      (ContinuousLinearMap.fst ℝ E (aDK K P D → ℝ)).toContinuousAffineMap⟩
  have j6 {z : E × (aDK K P D → ℝ)}
      (keh : z ∈ ({C.cXd i, C.cXe (i + 1)} : Set _)) :
      z.1 ∈ ({marks (T.order j), marks (T.order (j + 1))} : Set E) := by
    apply (T.rC3 j).subset
    refine ⟨kL ((C.fyS i).1 keh), ?_⟩
    rw [hmarks]
    exact rC4 K P D hD k9 B h labels C i keh
  obtain ⟨e, he, hei, heval⟩ := acCg hg hgi hf
    (T.d0P j) ((image_mono hgo).trans hj) hfi
    (hg0 ▸ j6 (Or.inl rfl)) (hg1 ▸ j6 (Or.inr rfl))
  let e' := (Homeomorph.setCongr ax9.symm).trans e
  have he' : e'.f8 := ⟨Prod.fst, ax9 ▸ hf, fun x ↦ heval _⟩
  exact ⟨j, e', he', he'.symm, fun x ↦ heval _⟩
theorem acCh
    (hP : P ≤ K.lJ.pZ)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hz : ∀ i x, x ∈ (B i.1).piece i.2 →
      (h i x = 0 ↔ x ∈ (B i.1).aJb i.2))
    (marks : Fin 4 → E) (hm : Function.Injective marks)
    (hmarks : range marks = ekg K P D k9 B)
    (T : cjz
      (K.aaB.aH1 (aT4 K P hP))
      (K.aaB.bez (aT4 K P hP)) marks) :
    ∃ order : Fin 4 ≃ Fin 4, ∀ i, ∃ e : C.gap i ≃ₜ T.rim (order i),
      e.f8 ∧ e.symm.f8 ∧
        ∀ x, (e x : E) = (x : E × (aDK K P D → ℝ)).1 := by
  classical
  choose a e he hei heval using fun i ↦ acB9
    K P D hD k9 B h labels C hP hbound hz marks hmarks T i
  have himage (i : Fin 4) : Prod.fst '' C.gap i = T.rim (a i) := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      exact heval i ⟨z, hz⟩ ▸ (e i ⟨z, hz⟩).property
    · intro x hx
      refine ⟨(e i).symm ⟨x, hx⟩, ((e i).symm ⟨x, hx⟩).property, ?_⟩
      exact (heval i _).symm.trans
        (congrArg Subtype.val ((e i).apply_symm_apply ⟨x, hx⟩))
  have ngT : (⋃ i, C.gap i) ⊆ bNO K P D hD k9 B h := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact i3d K P D hD k9 B h (C.geJ i hi)
  have hf : InjOn Prod.fst ((⋃ i, C.gap i) \ Prod.fst ⁻¹' range marks) := by
    intro p hp q hq hpq
    have hprim : p.1 ∈ K.aaB.bez (aT4 K P hP) := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp.1
      exact T.rC5.subset (mem_iUnion.mpr ⟨a i, (himage i).subset ⟨p, hi, rfl⟩⟩)
    have hnot : p.1 ∉ geK K P D k9 B := by
      intro bix
      apply hp.2
      rw [mem_preimage, hmarks]
      exact (acCi K P D k9 B hP).subset
        ⟨bix, hprim⟩
    obtain ⟨z, aiS⟩ := rC6 K P D hD k9
      B h hbound hz ⟨p, ngT hp.1, rfl⟩ hnot
    have hpz : p = z := aiS.subset ⟨ngT hp.1, rfl⟩
    have hqz : q = z := aiS.subset ⟨ngT hq.1, hpq.symm⟩
    exact hpz.trans hqz.symm
  have ha : Function.Injective a := by
    intro i j hij
    by_contra hne
    obtain ⟨y, hy, csQ⟩ := T.acCj hm (a i)
    obtain ⟨x, hx, hfx⟩ := (himage i).symm.subset hy
    obtain ⟨z, hz, hfz⟩ := (himage j).symm.subset (hij ▸ hy)
    have hxz := hf
      ⟨mem_iUnion.mpr ⟨i, hx⟩, by simpa only [mem_preimage, hfx] using csQ⟩
      ⟨mem_iUnion.mpr ⟨j, hz⟩, by simpa only [mem_preimage, hfz] using csQ⟩
      (hfx.trans hfz.symm)
    exact disjoint_left.mp (C.ngU hne) hx (hxz.symm ▸ hz)
  exact ⟨Equiv.ofBijective a ⟨ha, Finite.surjective_of_injective ha⟩,
    fun i ↦ ⟨e i, he i, hei i, heval i⟩⟩
end PoincareMT.aY.ash
end
section
open Set Geometry Classical
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype K.vertices]
  [Fintype K.aaB.faces]
  (P : SimpleGraph K.vertices)
  (D : SimpleGraph (PreAbstractSimplicialComplex.afK.Triangle
    K.lJ.toPreAbstractSimplicialComplex))
  (k9 : ∀ e ∈ K.faces, e.card = 2 →
    {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
  (B : ∀ s : ayD K P D,
    aQc K (aGU K P k9 s.val))
  (labels : ayD K P D ≃ Fin 2)
noncomputable def bRt (i : Fin 4) : E :=
  let j := bnN K P D labels i
  aK5 K (aGU K P k9 j.1.val) ((B j.1).ends j.2)
omit [Fintype K.aaB.faces] in
theorem rDh :
    Function.Injective (fun s : ayD K P D =>
      aGU K P k9 s.val) := by
  intro s t he
  apply Subtype.ext
  apply (br2 K.lJ.toPreAbstractSimplicialComplex P
    (dKu K k9)).injective
  exact Subtype.ext he
private theorem i3l (s : ayD K P D) (i : Fin 2) :
    (B s).ends i ∈ (aGU K P k9 s.val).val := by
  fin_cases i <;> simp [(B s).bEn]
private theorem acCM (s : ayD K P D) :
    Function.Injective (B s).ends := by
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact ((B s).dIx he).elim
  · exact ((B s).dIx he.symm).elim
  · rfl
theorem i3m :
    Function.Injective (bRt K P D k9 B labels) := by
  have acCN : Function.Injective (fun i : aDK K P D =>
      aK5 K (aGU K P k9 i.1.val) ((B i.1).ends i.2)) := by
    rintro ⟨s,i⟩ ⟨t,j⟩ he
    have hst : s = t := by
      by_contra hne
      exact i3f K _ _ _ _
        (i3l K P D k9 B s i) (i3l K P D k9 B t j)
        (Or.inl (fun h => hne (rDh K P D k9 h))) he
    subst t
    have hij : i = j := by
      by_contra hne
      exact i3f K _ _ _ _
        (i3l K P D k9 B s i) (i3l K P D k9 B s j)
        (Or.inr (fun h => hne (acCM K P D k9 B s h))) he
    exact Prod.ext rfl hij
  exact acCN.comp (bnN K P D labels).injective
theorem ktk (s : ayD K P D) (j : Fin 2) :
    bRt K P D k9 B labels
        ((bnN K P D labels).symm (s,j)) =
      aK5 K (aGU K P k9 s.val) ((B s).ends j) := by
  unfold bRt
  dsimp only
  rw [(bnN K P D labels).apply_symm_apply (s,j)]
theorem nhe :
    range (bRt K P D k9 B labels) =
      ekg K P D k9 B := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    let j := bnN K P D labels i
    apply mem_iUnion.mpr
    refine ⟨j.1,?_⟩
    change aK5 K (aGU K P k9 j.1.val)
      ((B j.1).ends j.2) ∈ _
    generalize hj : j.2 = k
    fin_cases k <;> simp
  · intro hx
    obtain ⟨s,hs⟩ := mem_iUnion.mp hx
    rcases hs with hs | hs
    · refine ⟨(bnN K P D labels).symm (s,0),?_⟩
      exact (ktk K P D k9 B labels s 0).trans hs.symm
    · refine ⟨(bnN K P D labels).symm (s,1),?_⟩
      have hs' : x = aK5 K (aGU K P k9 s.val)
        ((B s).ends 1) := hs
      exact (ktk K P D k9 B labels s 1).trans hs'.symm
theorem rDi
    (hP : P ≤ K.lJ.pZ) (i : Fin 4) :
    bRt K P D k9 B labels i ∈
      K.aaB.bez (aT4 K P hP) := by
  let j := bnN K P D labels i
  apply ngX K P hP
  · exact (br2 K.lJ.toPreAbstractSimplicialComplex P
      (dKu K k9) j.1.val).property
  · exact i3l K P D k9 B j.1 j.2
theorem acCO
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (hP : P ≤ K.lJ.pZ) (duN : P.IsTree) :
    Nonempty (cjz
      (K.aaB.aH1 (aT4 K P hP))
      (K.aaB.bez (aT4 K P hP))
      (bRt K P D k9 B labels)) :=
  acCP
    (acCm K hpure k9 abz P hP duN)
    _ (i3m K P D k9 B labels)
    (rDi K P D k9 B labels hP)
end PoincareMT.aY.ash
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acfu {T C : Set P2}
    (c : Ann ≃ₜ T) (b : Bool) (gamma : Circle ≃ₜ C)
    (hval : ∀ z, (c (ab3 b z) : P2) = gamma z) (x : Ann) :
    (c x : P2) ∈ C ↔ depth 8 (x : P2) = (if b then 1 else -1) := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := gamma.surjective ⟨c x, hx⟩
    have hcx : c (ab3 b z) = c x :=
      Subtype.ext ((hval z).trans (congrArg Subtype.val hz))
    rw [← c.injective hcx]
    exact bcZ b z
  · intro hx
    obtain ⟨z, rfl⟩ := (beC b).symm.subset hx
    rw [hval]
    exact (gamma z).property
theorem acfb {T₀ T₁ C : Set P2}
    (O : Ann ≃ₜ T₀) (J : Ann ≃ₜ T₁) (gamma : Circle ≃ₜ C)
    (hO : O.f8) (hJ : J.f8)
    (hcover : T₀ ∪ T₁ = Ann) (hinter : T₀ ∩ T₁ = C)
    (eyU : ∀ z : Circle, (O (ab3 false z) : P2) = ab3 false z)
    (d5E : ∀ z : Circle, (O (ab3 true z) : P2) = gamma z)
    (bCu : ∀ z : Circle, (J (ab3 false z) : P2) = gamma z)
    (ncO : ∀ z : Circle, (J (ab3 true z) : P2) = ab3 true z) :
    ∃ G : Ann ≃ₜ Ann, G.f8 ∧
      (∀ b z, G (ab3 b z) = ab3 b z) ∧
      ∀ z : Circle, (G (aU1 z) : P2) = gamma z := by
  obtain ⟨S₀, hS₀, hd₀, rvL, ncR⟩ := rvC false
  obtain ⟨S₁, hS₁, hd₁, rvM, rvN⟩ := rvC true
  simp only [Bool.false_eq_true, ↓reduceIte] at hd₀ rvL ncR hd₁ rvM rvN
  let e₀ := S₀.symm.trans O
  let e₁ := S₁.symm.trans J
  have hover (x : ejT false) :
      (x : P2) ∈ ejT true ↔ (e₀ x : P2) ∈ T₁ := by
    have ahb := hd₀ (S₀.symm x)
    rw [S₀.apply_symm_apply] at ahb
    have ht : (e₀ x : P2) ∈ T₁ ↔ (O (S₀.symm x) : P2) ∈ C := by
      change (O (S₀.symm x) : P2) ∈ T₁ ↔ _
      rw [← hinter]
      exact (and_iff_right (O _).property).symm
    rw [ht, acfu O true gamma d5E]
    change ((x : P2) ∈ Ann ∧ 0 ≤ depth 8 (x : P2)) ↔
      depth 8 (S₀.symm x : P2) = 1
    have hx := x.property.2
    change depth 8 (x : P2) ≤ 0 at hx
    constructor
    · intro h
      linarith [h.2]
    · intro h
      exact ⟨x.property.1, by linarith⟩
  have hagree (x : P2) (hx₀ : x ∈ ejT false)
      (hx₁ : x ∈ ejT true) :
      (e₀ ⟨x, hx₀⟩ : P2) = e₁ ⟨x, hx₁⟩ := by
    have hz : depth 8 x = 0 := le_antisymm hx₀.2 hx₁.2
    have hd0 := hd₀ (S₀.symm ⟨x, hx₀⟩)
    have hd1 := hd₁ (S₁.symm ⟨x, hx₁⟩)
    rw [S₀.apply_symm_apply, hz] at hd0
    rw [S₁.apply_symm_apply, hz] at hd1
    have h0 : depth 8 (S₀.symm ⟨x, hx₀⟩ : P2) = 1 := by linarith
    have h1 : depth 8 (S₁.symm ⟨x, hx₁⟩ : P2) = -1 := by linarith
    obtain ⟨z, hz⟩ := (beC true).symm.subset h0
    obtain ⟨w, hw⟩ := (beC false).symm.subset h1
    have hzw : z = w := by
      have hc : aU1 z = aU1 w := by
        apply Subtype.ext
        rw [← ncR, ← rvM, hz, hw, S₀.apply_symm_apply, S₁.apply_symm_apply]
      exact congrArg Prod.snd (axd.injective hc)
    change (O (S₀.symm ⟨x, hx₀⟩) : P2) = J (S₁.symm ⟨x, hx₁⟩)
    rw [← hz, ← hw, d5E, bCu, hzw]
  obtain ⟨G, hG, hG₀, hG₁⟩ := Homeomorph.a8h e₀ e₁
    (hS₀.symm.trans hO) (hS₁.symm.trans hJ) hover hagree
  let G' := (Homeomorph.setCongr kqZ.symm).trans
    (G.trans (Homeomorph.setCongr hcover))
  have hG' : G'.f8 := hG.setCongr kqZ hcover
  have hleft (z : Ann) : (G' ⟨S₀ z, kqZ.subset (Or.inl (S₀ z).property)⟩ : P2) = O z := by
    change (G ⟨S₀ z, _⟩ : P2) = _
    rw [hG₀]
    change (O (S₀.symm (S₀ z)) : P2) = O z
    rw [S₀.symm_apply_apply]
  have hright (z : Ann) : (G' ⟨S₁ z, kqZ.subset (Or.inr (S₁ z).property)⟩ : P2) = J z := by
    change (G ⟨S₁ z, _⟩ : P2) = _
    rw [hG₁]
    change (J (S₁.symm (S₁ z)) : P2) = J z
    rw [S₁.symm_apply_apply]
  refine ⟨G', hG', ?_, ?_⟩
  · intro b z
    apply Subtype.ext
    cases b
    · have h := hleft (ab3 false z)
      have heq : (⟨S₀ (ab3 false z), (S₀ _).property.1⟩ : Ann) = ab3 false z :=
        Subtype.ext (rvL z)
      rw [heq] at h
      exact h.trans (eyU z)
    · have h := hright (ab3 true z)
      have heq : (⟨S₁ (ab3 true z), (S₁ _).property.1⟩ : Ann) = ab3 true z :=
        Subtype.ext (rvN z)
      rw [heq] at h
      exact h.trans (ncO z)
  · intro z
    have h := hleft (ab3 true z)
    have heq : (⟨S₀ (ab3 true z), (S₀ _).property.1⟩ : Ann) = aU1 z :=
      Subtype.ext (ncR z)
    rw [heq] at h
    exact h.trans (d5E z)
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
private theorem kq5 (A : V ≃ᴬ[ℝ] V) {F : (ℝ × V) → V}
    (hF : ∀ K : SimplicialComplex ℝ V, K.faces.Finite →
      fF F (Icc (0 : ℝ) 1 ×ˢ K.space)) :
    ∀ K : SimplicialComplex ℝ V, K.faces.Finite →
      fF (fun z : ℝ × V => A.symm (F (z.1, A z.2)))
        (Icc (0 : ℝ) 1 ×ˢ K.space) := by
  intro K hK
  have hAK : fF A K.space := by
    simpa only [ContinuousAffineEquiv.coe_toContinuousAffineMap] using
      (K.wY A.toContinuousAffineMap).afb hK
  obtain ⟨K', hK', hKs, _⟩ := hAK.inverse (fun x _ => A.symm_apply_apply x)
  have hf := hF K' hK'
  rw [hKs] at hf
  let j : (ℝ × V) ≃ᴬ[ℝ] (ℝ × V) :=
    (ContinuousAffineEquiv.refl ℝ ℝ).prodCongr A
  have cAF : j.symm '' (Icc (0 : ℝ) 1 ×ˢ (A '' K.space)) = Icc (0 : ℝ) 1 ×ˢ K.space := by
    ext p
    constructor
    · rintro ⟨q, ⟨ht, ⟨x, hx, hax⟩⟩, rfl⟩
      refine ⟨ht, ?_⟩
      change A.symm q.2 ∈ K.space
      rw [← hax, A.symm_apply_apply]
      exact hx
    · intro hp
      exact ⟨j p, ⟨hp.1, ⟨p.2, hp.2, rfl⟩⟩, j.symm_apply_apply p⟩
  have h := (hf.b72 j).postcomp A.symm.toContinuousAffineMap
  rw [cAF] at h
  exact h
theorem aceD {r : ℝ → V}
    (hr : fF r (Icc 0 1)) (hi : InjOn r (Icc 0 1))
    (ju : ∀ t ∈ Icc (0 : ℝ) 1, (r t).2 ∈ Icc (-1 : ℝ) 1)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, (r t).2 ∈ Ioo (-1 : ℝ) 1)
    (acR : (r 0).2 = -1) (htop : (r 1).2 = 1)
    (gYM : (r 0).1 = 0) (gYN : (r 1).1 = 0)
    (aXZ : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ∀ k : ℤ, r s = r t + (32 * (k : ℝ), 0) → s = t ∧ k = 0)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 32)
    (hfinite : {x ∈ Icc (0 : ℝ) 1 | ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)}.Finite)
    (hreg : ∀ (x : ℝ) (k : ℤ), x ∈ Icc (0 : ℝ) 1 → (r x).1 = c + 32 * (k : ℝ) →
      ∃ a b m : ℝ, 0 ≤ a ∧ a < x ∧ x < b ∧ b ≤ 1 ∧ m ≠ 0 ∧
        ∀ y ∈ Icc a b, (r y).1 - (c + 32 * (k : ℝ)) = m * (y - x))
    (kS : ∃ x ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, (r x).1 = c + 32 * (k : ℝ)) :
    ∃ (n : ℤ) (lo hi : ℝ) (D D' : Set V) (H J : I → V ≃ₜ V)
        (F Fi G Gi : (ℝ × V) → V),
      -32 < lo ∧ lo < 0 ∧ 0 < hi ∧ hi < 32 ∧ hi - lo < 32 ∧
      c8 V D (frontier D) ∧ c8 V D' (frontier D') ∧
      D ∪ D' ⊆ Ioo (-1 : ℝ) 1 ×ˢ Icc lo hi ∧
      H 0 = Homeomorph.refl V ∧ J 0 = Homeomorph.refl V ∧
      Continuous (fun z : I × V => H z.1 z.2) ∧
      Continuous (fun z : I × V => (H z.1).symm z.2) ∧
      Continuous (fun z : I × V => J z.1 z.2) ∧
      Continuous (fun z : I × V => (J z.1).symm z.2) ∧
      (∀ t : I, ∀ x : V, x ∉ interior D → H t x = x) ∧
      (∀ t : I, ∀ x : V, x ∉ interior D' → J t x = x) ∧
      (∀ t : I, ∀ x : V, F ((t : ℝ), x) = H t x) ∧
      (∀ t : I, ∀ x : V, Fi ((t : ℝ), x) = (H t).symm x) ∧
      (∀ t : I, ∀ x : V, G ((t : ℝ), x) = J t x) ∧
      (∀ t : I, ∀ x : V, Gi ((t : ℝ), x) = (J t).symm x) ∧
      (∀ K : SimplicialComplex ℝ V, K.faces.Finite →
        fF F (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Fi (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF G (Icc (0 : ℝ) 1 ×ˢ K.space) ∧
        fF Gi (Icc (0 : ℝ) 1 ×ˢ K.space)) ∧
      let Q (j : ℤ) := aEi r (c + 32 * (n : ℝ) + 32 * (j : ℝ))
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.Finite ∧
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Q j x))).2 = 0}.ncard + 2 =
        {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (r x).1 = c + 32 * (j : ℝ)}.ncard ∧
      (∀ j : ℤ, ∀ x ∈ Icc (0 : ℝ) 1, (J 1 (H 1 (Q j x))).2 = 0 →
        ∃ u v m : ℝ, 0 ≤ u ∧ u < x ∧ x < v ∧ v ≤ 1 ∧ m ≠ 0 ∧
          ∀ y ∈ Icc u v, (J 1 (H 1 (Q j y))).2 = m * (y - x)) := by
  rcases acfO hreg kS with habove | habove
  · exact rvS hr hi ju kZ acR htop
      gYM gYN aXZ hc.1 hfinite hreg habove
  obtain ⟨n, lo, up, D, D', H, J, F, Fi, G, Gi, hlo, kq6, jMU, hup, oT,
    hD, hD', aa9, hH0, hJ0, hHc, ncD, hJc, gdM, auH, bXY,
    hF, hFi, hG, hGi, hPL, hfin, hcount, l7⟩ :=
    rvS
      (acfJ hr) (acfK hi)
      ju kZ acR htop
      (by change -(r 0).1 = 0; rw [gYM, neg_zero])
      (by change -(r 1).1 = 0; rw [gYN, neg_zero])
      (acfM aXZ) (by linarith [hc.2])
      (acfN hfinite) (acfL hreg) habove
  let A : V ≃ᴬ[ℝ] V := ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)).toContinuousAffineEquiv
  have hA (x : V) : A x = (x.1, -x.2) := rfl
  have hAi (x : V) : A.symm x = (x.1, -x.2) := rfl
  let H' (t : I) : V ≃ₜ V := A.toHomeomorph.trans ((H t).trans A.symm.toHomeomorph)
  let J' (t : I) : V ≃ₜ V := A.toHomeomorph.trans ((J t).trans A.symm.toHomeomorph)
  let F' (z : ℝ × V) := A.symm (F (z.1, A z.2))
  let Fi' (z : ℝ × V) := A.symm (Fi (z.1, A z.2))
  let G' (z : ℝ × V) := A.symm (G (z.1, A z.2))
  let Gi' (z : ℝ × V) := A.symm (Gi (z.1, A z.2))
  have hball {S : Set V} (hS : c8 V S (frontier S)) :
      c8 V (A.symm '' S) (frontier (A.symm '' S)) := by
    have hh := hS.affine_image A.symm.toContinuousAffineMap A.symm.injective.injOn
    change c8 V (A.symm.toHomeomorph '' S)
      (A.symm.toHomeomorph '' frontier S) at hh
    rw [A.symm.toHomeomorph.image_frontier] at hh
    exact hh
  have hfix {S : Set V} {M : I → V ≃ₜ V}
      (hM : ∀ t : I, ∀ x : V, x ∉ interior S → M t x = x) :
      ∀ t : I, ∀ x : V, x ∉ interior (A.symm '' S) →
        A.symm (M t (A x)) = x := by
    intro t x hx
    rw [hM t (A x) (fun hi => hx ?_), A.symm_apply_apply]
    change x ∈ interior (A.symm.toHomeomorph '' S)
    rw [← A.symm.toHomeomorph.image_interior]
    exact ⟨A x, hi, A.symm_apply_apply x⟩
  let Q (j : ℤ) := aEi r (c + 32 * ((-n - 1 : ℤ) : ℝ) + 32 * (j : ℝ))
  let Qr (j : ℤ) := aEi (dvu r)
    ((32 - c) + 32 * (n : ℝ) + 32 * (j : ℝ))
  have hQ (j : ℤ) (x : ℝ) : A (Q j x) = Qr (-j) x := by
    apply Prod.ext
    · rfl
    · change -((r x).1 - (c + 32 * ((-n - 1 : ℤ) : ℝ) + 32 * (j : ℝ))) =
        -(r x).1 - ((32 - c) + 32 * (n : ℝ) + 32 * ((-j : ℤ) : ℝ))
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]
      ring
  have hvalue (j : ℤ) (x : ℝ) : (J' 1 (H' 1 (Q j x))).2 =
      -(J 1 (H 1 (Qr (-j) x))).2 := by
    change (A.symm (J 1 (A (A.symm (H 1 (A (Q j x))))))).2 = _
    rw [A.apply_symm_apply, hQ, hAi]
  have axW : {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J' 1 (H' 1 (Q j x))).2 = 0} =
      {x ∈ Icc (0 : ℝ) 1 | ∃ j : ℤ, (J 1 (H 1 (Qr j x))).2 = 0} := by
    ext x
    constructor
    · rintro ⟨hx, j, hj⟩
      rw [hvalue, neg_eq_zero] at hj
      exact ⟨hx, -j, hj⟩
    · rintro ⟨hx, j, hj⟩
      refine ⟨hx, -j, ?_⟩
      rw [hvalue, neg_neg, hj, neg_zero]
  refine ⟨-n - 1, -up, -lo, A.symm '' D, A.symm '' D', H', J', F', Fi', G', Gi',
    by linarith, by linarith, by linarith, by linarith, by linarith,
    hball hD, hball hD', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfix auH, hfix bXY,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hh := aa9 (Or.inl hy)
      exact ⟨hh.1, ⟨neg_le_neg hh.2.2, neg_le_neg hh.2.1⟩⟩
    · have hh := aa9 (Or.inr hy)
      exact ⟨hh.1, ⟨neg_le_neg hh.2.2, neg_le_neg hh.2.1⟩⟩
  · apply Homeomorph.ext
    intro x
    change A.symm (H 0 (A x)) = x
    rw [hH0]
    exact A.symm_apply_apply x
  · apply Homeomorph.ext
    intro x
    change A.symm (J 0 (A x)) = x
    rw [hJ0]
    exact A.symm_apply_apply x
  · exact A.symm.continuous.comp (hHc.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · exact A.symm.continuous.comp (ncD.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · exact A.symm.continuous.comp (hJc.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · exact A.symm.continuous.comp (gdM.comp (continuous_fst.prodMk (A.continuous.comp continuous_snd)))
  · intro t x
    change A.symm (F ((t : ℝ), A x)) = A.symm (H t (A x))
    rw [hF]
  · intro t x
    change A.symm (Fi ((t : ℝ), A x)) = A.symm ((H t).symm (A x))
    rw [hFi]
  · intro t x
    change A.symm (G ((t : ℝ), A x)) = A.symm (J t (A x))
    rw [hG]
  · intro t x
    change A.symm (Gi ((t : ℝ), A x)) = A.symm ((J t).symm (A x))
    rw [hGi]
  · intro K hK
    exact ⟨kq5 A (fun L hL => (hPL L hL).1) K hK,
      kq5 A (fun L hL => (hPL L hL).2.1) K hK,
      kq5 A (fun L hL => (hPL L hL).2.2.1) K hK,
      kq5 A (fun L hL => (hPL L hL).2.2.2) K hK⟩
  · change _ ∧ _ ∧ ∀ j : ℤ, ∀ x ∈ Icc (0 : ℝ) 1,
        (J' 1 (H' 1 (Q j x))).2 = 0 → _
    refine ⟨?_, ?_, ?_⟩
    · rw [axW]
      exact hfin
    · rw [axW]
      rw [rvR] at hcount
      exact hcount
    · intro j x hx hz
      rw [hvalue, neg_eq_zero] at hz
      obtain ⟨u, v, m, hu, hux, hxv, hv, hm, oA⟩ := l7 (-j) x hx hz
      refine ⟨u, v, -m, hu, hux, hxv, hv, neg_ne_zero.mpr hm, ?_⟩
      intro y hy
      rw [hvalue, oA y hy]
      ring
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY
open afP
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "V" => ((Fin 1 ⊕ Fin 2) → ℝ)
local notation "W" => (ℝ × (ℝ × ℝ))
local notation "J" => Finset.univ.map (Function.Embedding.inl : Fin 1 ↪ Fin 1 ⊕ Fin 2)
private theorem abFD (x : V1) :
    x 0 ∈ Icc (-1 : ℝ) 1 ↔ x ∈ closedBall (0 : V1) 1 := by
  rw [mem_closedBall_zero_iff, ← gbW, Real.norm_eq_abs]
  exact abs_le.symm
private theorem abFE (x : V1) :
    x 0 ∈ ({-1, 1} : Set ℝ) ↔ x ∈ sphere (0 : V1) 1 := by
  rw [mem_sphere_zero_iff_norm, ← gbW, Real.norm_eq_abs]
  simp only [mem_insert_iff, mem_singleton_iff, abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
  exact or_comm
private theorem abFF (x : V) :
    ahR x ∈ aoP ↔
      (fun i => x (Sum.inl i)) ∈ closedBall (0 : V1) 1 ∧
      (fun i => x (Sum.inr i)) ∈ closedBall (0 : V2) 2 := by
  change (x (Sum.inl 0) ∈ Icc (-1 : ℝ) 1 ∧
    (x (Sum.inr 0), x (Sum.inr 1)) ∈ closedBall (0 : ℝ × ℝ) 2) ↔ _
  rw [abFD (fun i => x (Sum.inl i))]
  simp only [mem_closedBall_zero_iff, ei4 (fun i => x (Sum.inr i))]
private theorem m3F (x : V) :
    ahR x ∈ aV2 ↔
      (fun i => x (Sum.inl i)) ∈ sphere (0 : V1) 1 ∧
      (fun i => x (Sum.inr i)) ∈ closedBall (0 : V2) (3 / 2) := by
  change (x (Sum.inl 0) ∈ ({-1, 1} : Set ℝ) ∧
    (x (Sum.inr 0), x (Sum.inr 1)) ∈ closedBall (0 : ℝ × ℝ) (3 / 2)) ↔ _
  rw [abFE (fun i => x (Sum.inl i))]
  simp only [mem_closedBall_zero_iff, ei4 (fun i => x (Sum.inr i))]
private theorem rh4 : aV2 ⊆ frontier aoP := by
  intro x hx
  have hs : x.1 = -1 ∨ x.1 = 1 := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hx.1
  have hi : x.1 ∈ Icc (-1 : ℝ) 1 := by
    rcases hs with hs | hs <;> rw [hs] <;> norm_num
  refine ⟨subset_closure ⟨hi,
    closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hx.2⟩, ?_⟩
  intro hxi
  rw [aoP, interior_prod_eq, interior_Icc] at hxi
  rcases hs with hs | hs
  · exact (lt_irrefl (-1 : ℝ)) (hs ▸ hxi.1.1)
  · exact (lt_irrefl (1 : ℝ)) (hs ▸ hxi.1.2)
variable (L : Submodule ℤ V2) {α : Type*}
  (e : α → Qa (lY (Fin 1) (Fin 2) L) V3)
  (T : dID L e)
  (region : dgT (Fin 1) (Fin 2) L e T.surface)
structure iYn where
  aFi : Set V
  b3J : Set V
  iYg : aFi = {y | (fun i => y (Sum.inl i)) ∈ closedBall (0 : V1) 1 ∧
    (fun i => y (Sum.inr i)) ∈ closedBall (0 : V2) 2} ∩
      (aU8 (Fin 1) (Fin 2) L) ⁻¹' region.region
  abFG : b3J =
    {y | (fun i => y (Sum.inl i)) ∈ closedBall (0 : V1) 1 ∧
      (fun i => y (Sum.inr i)) ∈ closedBall (0 : V2) 2} ∩
        (aU8 (Fin 1) (Fin 2) L) ⁻¹' T.surface
  radius : ℝ
  iYh : 1 < radius
  iYi : radius < 2
  compact : Qc aFi
  fxs : Qc b3J
  ei3 : aFi ⊆ ap1 J
  norm_le : ∀ y ∈ aFi, ‖y‖ ≤ radius
  dJO : aFi ≃ₜ region.region
  gbV : ∀ y : aFi,
    (dJO y : lY (Fin 1) (Fin 2) L) =
      aU8 (Fin 1) (Fin 2) L y
  rh5 : b3J ≃ₜ T.surface
  abFH : ∀ y : b3J,
    (rh5 y : lY (Fin 1) (Fin 2) L) =
      aU8 (Fin 1) (Fin 2) L y
  eEb : cdl ≃ₜ b3J
  rh6 : ∀ x : cdl,
    T.map x = aU8 (Fin 1) (Fin 2) L (eEb x)
  rh7 : ∀ x : cdl,
    (x : V1 × V2).1 ∈ sphere (0 : V1) 1 →
      ahR (eEb x) = btB x
  cMQ : ahR '' aFi ⊆ aoP
  du5 : (ahR '' aFi) ∩ frontier aoP = aV2
  iYo : b3J ⊆ aFi
  fxt : (ahR '' b3J) ∩ frontier aoP = bc7
  bem : closedBall (0 : V) 1 ⊆ aFi
  iYp : Disjoint (closedBall (0 : V) 1) b3J
  iYj : ∀ y ∈ aFi,
    aU8 (Fin 1) (Fin 2) L y ∈ frontier region.region ↔
      ahR y ∈ (ahR '' b3J) ∪ aV2
theorem aQR.abFI
    [DiscreteTopology L] {h : Qa (V1 × V2) V3}
    (retained : aQR (Fin 1) (Fin 2) L e h) :
    Nonempty (iYn L e T region) := by
  classical
  let c := (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 1) (Fin 2)
    (fun _ => ℝ)).toHomeomorph
  let C2 : Set (V1 × V2) := closedBall (0 : V1) 1 ×ˢ closedBall (0 : V2) 2
  let pi := aU8 (Fin 1) (Fin 2) L
  let pull (B : Set (V1 × V2)) : (c ⁻¹' B) ≃ₜ B :=
    (c.image (c ⁻¹' B)).trans (Homeomorph.setCongr (c.image_preimage B))
  obtain ⟨P, r, aQg, hP, hr1, hr2, hPr, q, hq⟩ :=
    retained.rh2 region
  have ctR : Qc T.surface := by
    let : CompactSpace (closedBall (0 : V1) 1 ×ˢ sphere (0 : V2) 1) :=
      isCompact_iff_compactSpace.mp
      ((isCompact_closedBall (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
    exact isCompact_iff_compactSpace.mpr T.parametrization.compactSpace
  obtain ⟨Z, b9l, hZ, qZ, hqZ⟩ := retained.m3D
    T.surface ctR (fun _ hx => (T.inside hx).1)
  let aFi : Set V := c ⁻¹' P
  let e4l : Set V := c ⁻¹' Z
  let qs : aFi ≃ₜ region.region := (pull P).trans q
  let qzs : e4l ≃ₜ T.surface := (pull Z).trans qZ
  let u : cdl ≃ₜ e4l := T.parametrization.trans qzs.symm
  have baD (x : V) : x ∈ aFi ↔ c x ∈ C2 ∧ pi x ∈ region.region := by
    change c x ∈ P ↔ _
    rw [aQg]
    rfl
  have fxw (x : V) : x ∈ e4l ↔ c x ∈ C2 ∧ pi x ∈ T.surface := by
    change c x ∈ Z ↔ _
    rw [b9l]
    rfl
  have hqs (x : aFi) :
      (qs x : lY (Fin 1) (Fin 2) L) = pi x := hq ⟨c x, x.property⟩
  have rh8 (x : e4l) :
      (qzs x : lY (Fin 1) (Fin 2) L) = pi x := hqZ ⟨c x, x.property⟩
  have m3G (x : cdl) : T.map x = pi (u x) := by
    have heq : qzs (u x) = T.parametrization x := qzs.apply_symm_apply (T.parametrization x)
    calc
      T.map x = (T.parametrization x : lY (Fin 1) (Fin 2) L) := T.map_eq x
      _ = (qzs (u x) : lY (Fin 1) (Fin 2) L) := congrArg Subtype.val heq.symm
      _ = pi (u x) := rh8 (u x)
  have hTP : T.surface ⊆ region.region := by
    intro x hx
    exact region.compact.isClosed.frontier_subset
      (region.frontier_eq.symm.subset (Or.inl hx))
  have hZP : e4l ⊆ aFi := fun x hx =>
    (baD x).mpr ⟨((fxw x).mp hx).1, hTP ((fxw x).mp hx).2⟩
  have hPC (x : V) (hx : x ∈ aFi) : c x ∈ C2 := ((baD x).mp hx).1
  have hPfree (x : V) (hx : x ∈ aFi) :
      (c x).2 ∈ ball (0 : V2) r := (hPr hx).2
  have iYl (x : V) :
      pi x ∈ frontier (p7 (Fin 1) (Fin 2) L) ↔
        (c x).1 ∈ sphere (0 : V1) 1 := by
    rw [p7, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero]
    exact and_iff_left (mem_univ _)
  have e4k (x : V) (hx : c x ∈ C2) :
      pi x ∈ aCn (Fin 1) (Fin 2) L (3 / 2) ↔
        ahR x ∈ aV2 := by
    constructor
    · rintro ⟨z, hz, iYm⟩
      have hzC : z ∈ C2 := ⟨sphere_subset_closedBall hz.1,
        closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hz.2⟩
      have heq : z = c x := retained.cEw hzC hx iYm
      apply (m3F x).mpr
      change (c x).1 ∈ sphere (0 : V1) 1 ∧ (c x).2 ∈ closedBall (0 : V2) (3 / 2)
      rwa [← heq]
    · intro hx'
      exact ⟨c x, (m3F x).mp hx', rfl⟩
  have hnorm (x : V) (hx : x ∈ aFi) : ‖x‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg (le_trans (by norm_num) hr1.le)).mpr
    intro i
    rcases i with i | i
    · exact (norm_le_pi_norm (c x).1 i).trans
        ((mem_closedBall_zero_iff.mp (hPC x hx).1).trans hr1.le)
    · exact (norm_le_pi_norm (c x).2 i).trans
        (mem_ball_zero_iff.mp (hPfree x hx)).le
  have cW (x : V) (hx : x ∈ aFi)
      (hxf : ahR x ∈ frontier aoP) :
      (c x).1 ∈ sphere (0 : V1) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    apply le_antisymm (mem_closedBall_zero_iff.mp (hPC x hx).1)
    by_contra hn
    have hb : ‖(c x).1‖ < 1 := lt_of_not_ge hn
    have hi : x (Sum.inl 0) ∈ Ioo (-1 : ℝ) 1 := by
      apply abs_lt.mp
      change ‖(c x).1 0‖ < 1
      rwa [gbW]
    have hf : (x (Sum.inr 0), x (Sum.inr 1)) ∈ ball (0 : ℝ × ℝ) 2 := by
      rw [mem_ball_zero_iff, ei4 (fun i => x (Sum.inr i))]
      exact (mem_ball_zero_iff.mp (hPfree x hx)).trans hr2
    apply hxf.2
    rw [aoP, interior_prod_eq, interior_Icc, interior_closedBall _ (by norm_num)]
    exact ⟨hi, hf⟩
  have kS : (ahR '' aFi) ∩ frontier aoP = aV2 := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, hxf⟩
      exact (e4k x (hPC x hx)).mp (region.gTx.subset
        ⟨((baD x).mp hx).2, (iYl x).mpr (cW x hx hxf)⟩)
    · intro y hy
      let x : V := ahR.symm y
      have hxy : ahR x = y := ahR.apply_symm_apply y
      have hs : ahR x ∈ aV2 := hxy.symm ▸ hy
      have hc : c x ∈ C2 := by
        have hv := (m3F x).mp hs
        exact ⟨sphere_subset_closedBall hv.1,
          closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hv.2⟩
      have hp : pi x ∈ region.region :=
        (region.gTx.symm.subset ((e4k x hc).mpr hs)).1
      exact ⟨⟨x, (baD x).mpr ⟨hc, hp⟩, hxy⟩, rh4 hy⟩
  have cOh (x : cdl) (hx : x.val.1 ∈ sphere (0 : V1) 1) :
      ahR (u x) = btB x := by
    let z : V1 × V2 := (x.val.1, (3 / 2 : ℝ) • x.val.2)
    have hzC : z ∈ C2 := by
      refine ⟨x.property.1, mem_closedBall_zero_iff.mpr ?_⟩
      change ‖(3 / 2 : ℝ) • x.val.2‖ ≤ 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
        mem_sphere_zero_iff_norm.mp x.property.2]
      norm_num
    have heq : c (u x) = z := retained.cEw
      (hPC _ (hZP (u x).property)) hzC
      ((m3G x).symm.trans (T.brW x ⟨hx, x.property.2⟩))
    exact congrArg bxL heq
  obtain ⟨std, hstd, gW0⟩ := rh9
  have abFK : (ahR '' e4l) ∩ frontier aoP = bc7 := by
    apply Subset.antisymm
    · rintro _ ⟨⟨y, hy, rfl⟩, hyf⟩
      let x := u.symm ⟨y, hy⟩
      have hxy : (u x : V) = y := congrArg Subtype.val (u.apply_symm_apply ⟨y, hy⟩)
      have hval : (T.parametrization x : lY (Fin 1) (Fin 2) L) = pi y := by
        exact (T.map_eq x).symm.trans ((m3G x).trans (congrArg pi hxy))
      have hxs : x.val.1 ∈ sphere (0 : V1) 1 := by
        apply (T.e16 x).mp
        rw [hval]
        exact (iYl y).mpr (cW y (hZP hy) hyf)
      have hb := cOh x hxs
      rw [hxy] at hb
      rw [hb]
      exact (m3H x).mpr hxs
    · intro y hy
      have hs : y.1 = -1 ∨ y.1 = 1 := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hy.1
      have hi : y ∈ aNn := by
        refine ⟨?_, hy.2⟩
        rcases hs with hs | hs <;> rw [hs] <;> norm_num
      let x := std.symm ⟨y, hi⟩
      have hxy : btB x = y :=
        (gW0 x).symm.trans (congrArg Subtype.val (std.apply_symm_apply ⟨y, hi⟩))
      have hxs : x.val.1 ∈ sphere (0 : V1) 1 :=
        (m3H x).mp (hxy.symm ▸ hy)
      have hyA : y ∈ aV2 := ⟨hy.1, sphere_subset_closedBall hy.2⟩
      exact ⟨⟨u x, (u x).property, (cOh x hxs).trans hxy⟩,
        rh4 hyA⟩
  have hunit (x : V) (hx : x ∈ closedBall (0 : V) 1) :
      c x ∈ closedBall (0 : V1) 1 ×ˢ closedBall (0 : V2) 1 := by
    have hn := mem_closedBall_zero_iff.mp hx
    constructor <;> apply mem_closedBall_zero_iff.mpr <;>
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    · intro i
      exact (norm_le_pi_norm x (Sum.inl i)).trans hn
    · intro i
      exact (norm_le_pi_norm x (Sum.inr i)).trans hn
  have lP : closedBall (0 : V) 1 ⊆ aFi := by
    intro x hx
    have hu := hunit x hx
    exact (baD x).mpr ⟨⟨hu.1, closedBall_subset_closedBall (by norm_num) hu.2⟩,
      region.bem ⟨c x, hu, rfl⟩⟩
  have hdis : Disjoint (closedBall (0 : V) 1) e4l := by
    apply Set.disjoint_left.mpr
    intro x hx hz
    exact (T.inside ((fxw x).mp hz).2).2 ⟨c x, hunit x hx, rfl⟩
  have aaW (x : V) (hx : x ∈ aFi) :
      pi x ∈ frontier region.region ↔
        ahR x ∈ (ahR '' e4l) ∪ aV2 := by
    rw [region.frontier_eq]
    constructor
    · rintro (hz | ha)
      · exact Or.inl ⟨x, (fxw x).mpr ⟨hPC x hx, hz⟩, rfl⟩
      · exact Or.inr ((e4k x (hPC x hx)).mp ha)
    · rintro (⟨y, hy, heq⟩ | ha)
      · have hyx : y = x := ahR.injective heq
        exact Or.inl ((fxw x).mp (hyx ▸ hy)).2
      · exact Or.inr ((e4k x (hPC x hx)).mpr ha)
  refine ⟨{
    aFi := aFi
    b3J := e4l
    iYg := Set.ext baD
    abFG := Set.ext fxw
    radius := r
    iYh := hr1
    iYi := hr2
    compact := c.isCompact_preimage.mpr hP
    fxs := c.isCompact_preimage.mpr hZ
    ei3 := ?_
    norm_le := hnorm
    dJO := qs
    gbV := hqs
    rh5 := qzs
    abFH := rh8
    eEb := u
    rh6 := m3G
    rh7 := cOh
    cMQ := fun _ hx => by
      obtain ⟨x, hx, rfl⟩ := hx
      exact (abFF x).mpr (hPC x hx)
    du5 := kS
    iYo := hZP
    fxt := abFK
    bem := lP
    iYp := hdis
    iYj := aaW
  }⟩
  intro x hx i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  have hbound := (norm_le_pi_norm (c x).1 j).trans
    (mem_closedBall_zero_iff.mp (hPC x hx).1)
  change ‖x (Sum.inl j)‖ ≤ 1 at hbound
  rw [Real.norm_eq_abs] at hbound
  exact hbound
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
variable {M E : Type*} [Qb M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem abMb
    (hdim : Module.finrank ℝ E = 3)
    (e4w : ∀ J : Finset (Fin 3), bwH (Fin 3 → ℝ) J) :
    OpenPartialHomeomorph.fxM (M := M) (E := E) := by
  let L : E ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofFinrankEq E (Fin 3 → ℝ) (by simpa using hdim)).toContinuousLinearEquiv
      |>.toContinuousAffineEquiv
  intro s lV d Q hQ hQO
  apply abMc
    (fun i : s => (i : Qa M E)) lV d Q hQ hQO
  intro X _ _ _ a hac hcover b hb K hK
  apply abJW L a hac hcover b hb K hK
  intro a hac hcover b hb K hK
  have hpoint (x : X) : ∃ i, x ∈ (a i).source :=
    mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  exact abKN a hac hpoint b hb e4w hK
theorem abMd
    (hdim : Module.finrank ℝ E = 3)
    (gck : bwH (Fin 3 → ℝ) ∅)
    (gcl : ∀ J : Finset (Fin 3), J.card = 1 →
      bwH (Fin 3 → ℝ) J)
    (gcm : ∀ J : Finset (Fin 3), J.card = 2 →
      bwH (Fin 3 → ℝ) J) :
    OpenPartialHomeomorph.fxM (M := M) (E := E) :=
  abMb hdim
    (abMe (by simp)
      gck gcl gcm)
end PoincareMT.aY
end
section
open Set Metric Geometry alF
namespace PoincareMT.aY.a57
local notation "P" => ((ℝ × ℝ) × ℝ)
local notation "V" => (Fin 3 → ℝ)
def middle : Set V := coordinates '' bUX (-(3 / 2)) (3 / 2)
def disk (j : Bool) : Set V := coordinates '' aA7 (bHf j)
private theorem rkv : bgk 1 ⊆ base 1 :=
  (b22 (by norm_num : (0 : ℝ) < 1)).1
private theorem abLb {a b t : ℝ} (ht : t ∈ Icc a b) :
    aA7 t ∩ rE a b = bzh t := by
  ext p
  constructor
  · rintro ⟨hd, hb⟩
    exact ⟨hb.1, hd.2⟩
  · intro hq
    refine ⟨⟨rkv hq.1, hq.2⟩, hq.1, ?_⟩
    rwa [show p.2 = t from hq.2]
private theorem m5x (j : Bool) :
    aA7 (bHf j) ∩
      (if j then dZY (3 / 2) 2 else dhJ (-2) (-(3 / 2))) =
        bzh (bHf j) := by
  cases j <;> simp only [bHf, Bool.false_eq_true, if_false, if_true]
  all_goals
    ext p
    constructor
    · rintro ⟨hd, ho⟩
      rcases ho with hb | ho
      · exact ⟨hb.1, hd.2⟩
      · have ht := hd.2
        have hu := ho.2
        change p.2 = _ at ht hu
        norm_num at ht hu
        linarith
    · intro hq
      refine ⟨⟨rkv hq.1, hq.2⟩, Or.inl ⟨hq.1, ?_⟩⟩
      change _ ≤ p.2 ∧ p.2 ≤ _
      have ht := hq.2
      change p.2 = _ at ht
      rw [ht]
      norm_num
private theorem abLc (j : Bool) :
    ((rE (-(3 / 2)) (3 / 2) ∪ aA7 (-(3 / 2))) ∪ aA7 (3 / 2)) ∩
      (if j then dZY (3 / 2) 2 else dhJ (-2) (-(3 / 2))) =
        bzh (bHf j) := by
  have agG := (dIA
    (by norm_num : -(3 / 2 : ℝ) < 3 / 2)).1
  apply Subset.antisymm
  · intro p hp
    have b26 := agG hp.1
    have ht : p.2 = bHf j := by
      cases j with
      | false =>
          change p.2 = -(3 / 2)
          rcases hp.2 with hb | he
          · exact le_antisymm hb.2.2 b26.2.1
          · have he' : p.2 = -2 := he.2
            linarith [b26.2.1]
      | true =>
          change p.2 = 3 / 2
          rcases hp.2 with hb | he
          · exact le_antisymm b26.2.2 hb.2.1
          · have he' : p.2 = 2 := he.2
            linarith [b26.2.2]
    exact (m5x j).subset ⟨⟨b26.1, ht⟩, hp.2⟩
  · intro p hp
    have hd := (e13 (bHf j)).1 hp
    refine ⟨?_, ((m5x j).symm.subset hp).2⟩
    cases j with
    | false => exact Or.inl (Or.inr hd)
    | true => exact Or.inr hd
noncomputable def source : ei9 frame := by
  refine {
    carrier := middle
    disk := disk
    ball := ?_
    cMQ := ?_
    gXn := ?_
    gXo := ?_
    du6 := ?_
    knV := ?_
    iY2 := ?_
  }
  · change c8 P middle ((side ∪ disk false) ∪ disk true)
    have h := (dIA
      (by norm_num : -(3 / 2 : ℝ) < 3 / 2)).affine_image
      coordinates.toContinuousAffineMap coordinates.injective.injOn
    change c8 P (coordinates '' bUX (-(3 / 2)) (3 / 2))
      (coordinates '' ((rE (-(3 / 2)) (3 / 2) ∪ aA7 (-(3 / 2))) ∪
        aA7 (3 / 2))) at h
    simpa only [image_union, middle, side, disk, bHf,
      Bool.false_eq_true, if_false, if_true] using h
  · change middle ⊆ Icc lowerBound upperBound
    rw [← m3B]
    apply image_mono
    intro p hp
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  · intro j
    exact (e13 (bHf j)).affine_image
      coordinates.toContinuousAffineMap coordinates.injective.injOn
  · intro j
    change (coordinates '' aA7 (bHf j)) ∩
      (coordinates '' (if j then dZY (3 / 2) 2 else
        dhJ (-2) (-(3 / 2)))) = coordinates '' bzh (bHf j)
    rw [← image_inter coordinates.injective, m5x]
  · intro j
    change (coordinates '' aA7 (bHf j)) ∩
      (coordinates '' rE (-(3 / 2)) (3 / 2)) = coordinates '' bzh (bHf j)
    rw [← image_inter coordinates.injective, abLb]
    cases j <;> norm_num [bHf]
  · apply Set.disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    have hqp : q = p := coordinates.injective heq
    subst q
    have hlo : p.2 = -(3 / 2) := hp.2
    have hhi : p.2 = 3 / 2 := hq.2
    linarith
  · intro j
    change (((coordinates '' rE (-(3 / 2)) (3 / 2)) ∪
      (coordinates '' aA7 (-(3 / 2)))) ∪ (coordinates '' aA7 (3 / 2))) ∩
        (coordinates '' (if j then dZY (3 / 2) 2 else
          dhJ (-2) (-(3 / 2)))) = coordinates '' bzh (bHf j)
    rw [← image_union, ← image_union, ← image_inter coordinates.injective,
      abLc]
theorem rkw : closedBall (0 : V) 1 ⊆ source.carrier := by
  intro x hx
  have hn : ∀ i, |x i| ≤ 1 := by
    have h := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
      (mem_closedBall_zero_iff.mp hx)
    simpa only [Real.norm_eq_abs] using h
  refine ⟨((x 0, x 1), x 2), ?_, ?_⟩
  · exact ⟨⟨abs_le.mp (hn 0), abs_le.mp (hn 1)⟩,
      by linarith [(abs_le.mp (hn 2)).1], by linarith [(abs_le.mp (hn 2)).2]⟩
  · ext i
    fin_cases i <;> rfl
end PoincareMT.aY.a57
end
section
open Set Metric
namespace PoincareMT.aY
local notation "W" => lY (Fin 0) (Fin 3) afV
local notation "Y" => ((Set.singleton c4n)ᶜ : Set W)
local notation "V3" => (Fin 3 → ℝ)
theorem abKL
    (h : Qa ayp.Ambient V3) (hsource : h.source = univ)
    (wall : ∀ e : Y → Qa Y V3, b2X e)
    (brown : dhy) (A : Set Y) (hA : Qc A) :
    ∃ (f : W → ayp.Ambient) (e : Y → Qa Y V3)
      (r : ℝ) (i : Y) (K : Set Y),
      IsLocalHomeomorphOn f Y ∧ j3 e univ ∧
      Qc K ∧ j3 e K ∧ Nonempty (oG e (frontier K)) ∧
      A ⊆ interior K ∧
      aPk V3 (interior ((Subtype.val : Y → W) '' K))ᶜ
        ((Subtype.val : Y → W) '' frontier K) ∧
      0 < r ∧ r ≤ 1 / 64 ∧
      (∀ j, EqOn (e j) (fun x : Y => h (f x)) (e j).source) ∧
      ∀ x : V3, ‖x‖ ≤ r →
        ∃ z : Y, (z : W) = (0, QuotientAddGroup.mk x) ∧
          z ∈ interior K ∧ z ∈ (e i).source ∧ e i z = h (ayp.vector x) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let : T2Space W := e4r.isEmbedding.t2Space
  let : CompactSpace W := e4r.symm.compactSpace
  have hY : IsOpen Y := isClosed_singleton.isOpen_compl
  obtain ⟨d, ch3, _, _⟩ := m5N
    (Fin 0) (Fin 3) afV (by simp)
  obtain ⟨j, hj⟩ := ch3 c4n
  let c := d j
  have hcY : c.sourceᶜ ⊆ Y := by
    intro x hx
    change x ≠ c4n
    intro heq
    exact hx (heq.symm ▸ hj)
  let A0 : Set Y := (Subtype.val : Y → W) ⁻¹' c.sourceᶜ
  have abON : (Subtype.val : Y → W) '' A0 = c.sourceᶜ :=
    image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨⟨x, hcY hx⟩, rfl⟩)
  have hA0 : Qc A0 := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [abON]
    exact c.open_source.isClosed_compl.isCompact)
  obtain ⟨f, e, r, i, K, hf, he, hK, hKD, hs, alI,
      hr, dsP, heq, ana⟩ :=
    abK5 h hsource wall (A ∪ A0) (hA.union hA0)
  have hc : (interior ((Subtype.val : Y → W) '' K))ᶜ ⊆ c.source := by
    intro x hx
    by_contra hn
    let y : Y := ⟨x, hcY hn⟩
    have hy : y ∈ interior K := alI (Or.inr hn)
    exact hx (hY.isOpenMap_subtype_val.image_interior_subset K ⟨y, hy, rfl⟩)
  obtain ⟨s⟩ := hs
  have hcap := hKD.abM7 brown hY hK s c hc
  exact ⟨f, e, r, i, K, hf, he, hK, hKD, ⟨s⟩,
    fun x hx => alI (Or.inl hx), hcap, hr, dsP, heq, ana⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem aafH
    (hD : Nonempty (aN6 F T hT P).carrier) {m n : ℕ}
    {gPJ : Fin m → l5.{u}}
    {gPK : Fin n → l5.{u}}
    (UB : aAF gPJ (F.slice T))
    (S : aAG gPK (aN6 F T hT P)) :
    Nonempty (aAG (Fin.append gPJ gPK)
      (aN5 F T hT P Set.univ)) := by
  have hI := kaH S.operations hD
  let R : aAG (Fin.append gPJ gPK)
      (a5Y (aN6 F T hT P) (F.slice T)) := {
    initial := a5Y S.initial (F.slice T)
    disjoint_union := qIO (kaf UB S.disjoint_union inferInstance hI)
      (Diffeomorph.sumComm (𝓡 3) (F.slice T).carrier ∞ S.initial.carrier)
    operations := kaI S.operations (F.slice T) }
  exact eZC R
    ((Diffeomorph.sumComm (𝓡 3) (aN6 F T hT P).carrier ∞
      (F.slice T).carrier).trans (aafI F T hT P))
theorem qJh
    (hD : Nonempty (aN6 F T hT P).carrier) {n : ℕ}
    (D : Fin n → l5.{u})
    (bhY : ∀ i, Qc (Set.univ : Set (D i).carrier))
    (efH : ∀ i, IsConnected (Set.univ : Set (D i).carrier))
    (efI : ∀ i,
      Nonempty (aYj (D i)) ∨ Nonempty (a4J (D i)))
    (S : aAG D (aN6 F T hT P)) :
    Nonempty (fqC F T hT) := by
  obtain ⟨m, rB, UB, iHa⟩ := mzD (F.slice T)
    (F.aLV T (F.aiI hT))
  obtain ⟨R⟩ := aafH F T hT P hD UB S
  obtain ⟨k, beta, ⟨Q⟩⟩ := z9b F T hT P R
  exact ⟨aafJ F T hT (aafK rB UB iHa
    (F.aLV T (F.aiI hT))
    D bhY efH efI beta Q)⟩
theorem aafL
    (hcount : 0 < (F.event T hT).w6) {n : ℕ}
    (D : Fin n → l5.{u})
    (bhY : ∀ i, Qc (Set.univ : Set (D i).carrier))
    (efH : ∀ i, IsConnected (Set.univ : Set (D i).carrier))
    (efI : ∀ i,
      Nonempty (aYj (D i)) ∨ Nonempty (a4J (D i)))
    (S : aAG D (aN6 F T hT P)) :
    Nonempty (fqC F T hT) :=
  qJh F T hT P
    (aafM F T hT P hcount)
    D bhY efH efI S
end PoincareMT.M38
end
