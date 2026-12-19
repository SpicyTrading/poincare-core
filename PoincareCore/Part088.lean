/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Geometry.Euclidean.Inversion.Basic
import PoincareCore.Part080
import PoincareCore.Part082
import PoincareCore.Part010
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => ContDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.M74
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private instance afwH : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
private noncomputable def qDW :
    Diffeomorph (𝓡 3) (𝓡 3) aBi aBi ∞ where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  contMDiff_toFun := contMDiff_neg_sphere
  contMDiff_invFun := contMDiff_neg_sphere
noncomputable def bbl (v : aBi) :
    Qb aBi cZ := chartAt cZ (-v)
private theorem myZ (v : aBi) :
    bbl v = stereographic' 3 v := by
  change stereographic' 3 (- -v) = stereographic' 3 v
  rw [neg_neg]
@[simp] theorem my0 (v : aBi) :
    (bbl v).source = {v}ᶜ := by
  rw [myZ, stereographic'_source]
@[simp] theorem qDX (v : aBi) :
    (bbl v).target = univ := by
  rw [myZ, stereographic'_target]
theorem qDY (v : aBi) :
    Qc (𝓡 3) (𝓡 3) ∞ (bbl v)
      (bbl v).source := contMDiffOn_chart
theorem qDZ (v : aBi) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (bbl v).symm := by
  apply contMDiffOn_univ.mp
  rw [← qDX v]
  exact contMDiffOn_chart_symm
private noncomputable def z6g (v : aBi) :
    (ℝ ∙ (v : E4))ᗮ ≃ₗᵢ[ℝ] cZ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere v)).repr
private theorem my1 (v : aBi) (z : cZ) :
    ((bbl v).symm z : E4) =
      (‖z‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • ((z6g v).symm z : E4) +
        (‖z‖ ^ 2 + 4)⁻¹ • (‖z‖ ^ 2 - 4) • (v : E4) := by
  rw [myZ, stereographic'_symm_apply]
  simp only [← Submodule.coe_norm, LinearIsometryEquiv.norm_map]
  rfl
@[simp] theorem my2 (v : aBi) :
    (bbl v).symm 0 = -v := by
  apply Subtype.ext
  rw [my1]
  norm_num [smul_smul]
noncomputable def buc (v : aBi) :
    Qb aBi cZ :=
  qDW.toHomeomorph.toOpenPartialHomeomorph.trans
    ((bbl v).trans
      ((LinearIsometryEquiv.neg ℝ :
        cZ ≃ₗᵢ[ℝ] cZ).toHomeomorph.toOpenPartialHomeomorph))
@[simp] theorem afwI (v x : aBi) :
    buc v x = -(bbl v (-x)) := rfl
@[simp] theorem qD0 (v : aBi) (z : cZ) :
    (buc v).symm z = -((bbl v).symm (-z)) := rfl
@[simp] theorem my3 (v : aBi) :
    (buc v).source = {-v}ᶜ := by
  ext x
  have hneg (y : aBi) : qDW y = -y := rfl
  simp [buc, my0, hneg, neg_eq_iff_eq_neg]
@[simp] theorem afwJ (v : aBi) :
    (buc v).target = univ := by
  simp [buc, qDX]
theorem z6h (v : aBi) :
    Qc (𝓡 3) (𝓡 3) ∞ (buc v)
      (buc v).source := by
  have hmid : Qc (𝓡 3) (𝓡 3) ∞
      (fun x : aBi => bbl v (-x)) (buc v).source := by
    apply (qDY v).comp contMDiff_neg_sphere.contMDiffOn
    intro x hx
    simpa only [my3, my0,
      mem_preimage, mem_compl_iff, mem_singleton_iff, neg_eq_iff_eq_neg] using hx
  exact contDiff_neg.contMDiff.comp_contMDiffOn hmid
theorem z6i (v : aBi) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (buc v).symm :=
  contMDiff_neg_sphere.comp ((qDZ v).comp
    contDiff_neg.contMDiff)
@[simp] theorem afwK (v : aBi) :
    (buc v).symm 0 = v := by
  rw [qD0, neg_zero, my2, neg_neg]
theorem qD1 (v : aBi) :
    (bbl v).source ∪ (buc v).source = univ := by
  ext x
  simp only [my0, my3,
    mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_cases hx : x = v
  · subst x
    exact Or.inr (ne_neg_of_mem_unit_sphere ℝ v)
  · exact Or.inl hx
theorem qD2 (v : aBi) {x : aBi}
    (hx : x ∈ (bbl v).source) :
    x ∈ (buc v).source ↔ bbl v x ≠ 0 := by
  rw [my3]
  simp only [mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h hzero
    have hleft := (bbl v).left_inv hx
    rw [hzero, my2] at hleft
    exact h hleft.symm
  · intro h heq
    apply h
    subst x
    have hright := (bbl v).right_inv (show (0 : cZ) ∈
      (bbl v).target by simp)
    rwa [my2] at hright
private theorem z6j (z : cZ) :
    EuclideanGeometry.inversion (0 : cZ) 2 z = (4 / ‖z‖ ^ 2) • z := by
  norm_num [EuclideanGeometry.inversion, div_pow]
theorem qD3 (v : aBi) {z : cZ}
    (hz : z ≠ 0) :
    (buc v).symm (EuclideanGeometry.inversion 0 2 z) =
      (bbl v).symm z := by
  rw [qD0]
  apply Subtype.ext
  change -((bbl v).symm (-EuclideanGeometry.inversion 0 2 z) : E4) = _
  rw [my1, my1]
  have hn : ‖EuclideanGeometry.inversion (0 : cZ) 2 z‖ = 4 / ‖z‖ := by
    have h := EuclideanGeometry.dist_inversion_center (0 : cZ) z 2
    norm_num at h
    exact h
  simp only [norm_neg, map_neg, Submodule.coe_neg, smul_neg, neg_add, neg_neg]
  rw [hn, z6j]
  simp only [map_smul, Submodule.coe_smul, ← neg_smul, smul_smul]
  have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hd0 : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  have he0 : (4 / ‖z‖) ^ 2 + 4 ≠ 0 := by positivity
  congr 1
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp
    ring
theorem z6k (v : aBi) {x : aBi}
    (hx0 : x ∈ (bbl v).source)
    (hx1 : x ∈ (buc v).source) :
    buc v x = EuclideanGeometry.inversion 0 2 (bbl v x) := by
  have hz := (qD2 v hx0).mp hx1
  have heq := qD3 v hz
  rw [(bbl v).left_inv hx0] at heq
  have hright := (buc v).right_inv
    (show EuclideanGeometry.inversion 0 2 (bbl v x) ∈
      (buc v).target by simp)
  rwa [heq] at hright
end PoincareMT.M74
end
section
open Set Metric
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace ak4
theorem z55 {P B : l5.{u}} {W : Set B.carrier}
    (E : ak4 P B univ W) (hW : IsOpen W) :
    Topology.IsOpenEmbedding E.map :=
  hW.isOpenEmbedding_subtypeVal.comp (E.toHomeomorph.isOpenEmbedding.comp
    (Homeomorph.Set.univ P.carrier).symm.isOpenEmbedding)
noncomputable def z56 {P B X : l5.{u}}
    {U V : Set X.carrier} (F : ak4 P X univ U)
    (E : ak4 B X univ V) (hUV : U ⊆ V) :
    ak4 P B univ (E.map ⁻¹' U) where
  map := E.inverse ∘ F.map
  inverse := F.inverse ∘ E.map
  aoi := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      change E.map (E.inverse (F.map x)) ∈ U
      have hx : F.map x ∈ U := F.aoi.subset (mem_image_of_mem _ (mem_univ x))
      rwa [E.z7 (hUV hx)]
    · intro hy
      refine ⟨F.inverse (E.map y), mem_univ _, ?_⟩
      change E.inverse (F.map (F.inverse (E.map y))) = y
      rw [F.z7 hy, E.tA (mem_univ y)]
  axZ := by
    apply Subset.antisymm (subset_univ _)
    intro x hx
    have hxU : F.map x ∈ U := F.aoi.subset (mem_image_of_mem _ hx)
    refine ⟨E.inverse (F.map x), ?_, ?_⟩
    · change E.map (E.inverse (F.map x)) ∈ U
      rwa [E.z7 (hUV hxU)]
    · change F.inverse (E.map (E.inverse (F.map x))) = x
      rw [E.z7 (hUV hxU), F.tA hx]
  tA := by
    intro x hx
    change F.inverse (E.map (E.inverse (F.map x))) = x
    rw [E.z7 (hUV (F.aoi.subset (mem_image_of_mem _ hx))), F.tA hx]
  z7 := by
    intro y hy
    change E.inverse (F.map (F.inverse (E.map y))) = y
    rw [F.z7 hy, E.tA (mem_univ y)]
  agA := E.yF.comp F.agA
    (fun _ hx => hUV (F.aoi.subset (mem_image_of_mem _ hx)))
  yF := F.yF.comp (E.agA.mono (subset_univ _))
    (fun _ hx => hx)
noncomputable def restrictSource {A B : l5.{u}}
    {U U' : Set A.carrier} {V : Set B.carrier}
    (E : ak4 A B U V) (hU : U' ⊆ U) :
    ak4 A B U' (E.map '' U') where
  map := E.map
  inverse := E.inverse
  aoi := rfl
  axZ := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa only [E.tA (hU hy)] using hy
    · intro hx
      exact ⟨E.map x, mem_image_of_mem _ hx, E.tA (hU hx)⟩
  tA := fun _ hx => E.tA (hU hx)
  z7 := fun _ hy => E.z7 (E.aoi.subset (image_mono hU hy))
  agA := E.agA.mono hU
  yF := E.yF.mono (fun _ hy => E.aoi.subset (image_mono hU hy))
end ak4
namespace ahm
variable {P B : l5.{u}} {W : Set B.carrier}
theorem myY (b : ahm B)
    (lC : b.map '' ball (0 : cZ) 2 ⊆ W) : b.closedBall ⊆ W :=
  (image_mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))).trans lC
noncomputable def frV (b : ahm B)
    (E : ak4 P B univ W) (hW : IsOpen W)
    (lC : b.map '' ball (0 : cZ) 2 ⊆ W) :
    ahm P where
  map := E.inverse ∘ b.map
  inverse := b.inverse ∘ E.map
  agA := E.yF.comp b.agA
    (fun _ hx => lC (mem_image_of_mem _ hx))
  yF := by
    apply b.yF.comp (E.agA.mono (subset_univ _))
    rintro _ ⟨x, hx, rfl⟩
    change E.map (E.inverse (b.map x)) ∈ b.map '' ball 0 2
    rw [E.z7 (lC (mem_image_of_mem _ hx))]
    exact mem_image_of_mem _ hx
  tA := by
    intro x hx
    change b.inverse (E.map (E.inverse (b.map x))) = x
    rw [E.z7 (lC (mem_image_of_mem _ hx)), b.tA hx]
  z7 := by
    rintro _ ⟨x, hx, rfl⟩
    change E.inverse (b.map (b.inverse (E.map (E.inverse (b.map x))))) = E.inverse (b.map x)
    rw [E.z7 (lC (mem_image_of_mem _ hx)), b.tA hx]
  open_embedding := by
    apply (E.z55 hW).of_comp
      (fun x : ball (0 : cZ) 2 => E.inverse (b.map x.1))
    have hcomp : E.map ∘ (fun x : ball (0 : cZ) 2 => E.inverse (b.map x.1)) =
        (fun x : ball (0 : cZ) 2 => b.map x.1) := by
      funext x
      exact E.z7 (lC (mem_image_of_mem _ x.2))
    rw [hcomp]
    exact b.open_embedding
theorem qDT (b : ahm B)
    (E : ak4 P B univ W) (hW : IsOpen W)
    (lC : b.map '' ball (0 : cZ) 2 ⊆ W)
    {x : cZ} (hx : x ∈ ball 0 2) :
    E.map ((b.frV E hW lC).map x) = b.map x :=
  E.z7 (lC (mem_image_of_mem _ hx))
theorem z57 (b : ahm B)
    (E : ak4 P B univ W) (hW : IsOpen W)
    (lC : b.map '' ball (0 : cZ) 2 ⊆ W) :
    (b.frV E hW lC).closedBall = E.inverse '' b.closedBall := by
  exact image_comp E.inverse b.map (Metric.closedBall 0 1)
theorem j9N (b : ahm B)
    (E : ak4 P B univ W) (hW : IsOpen W)
    (lC : b.map '' ball (0 : cZ) 2 ⊆ W) :
    (b.frV E hW lC).closedBall = E.map ⁻¹' b.closedBall := by
  rw [b.z57 E hW lC]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change E.map (E.inverse y) ∈ b.closedBall
    rwa [E.z7 (b.myY lC hy)]
  · intro hx
    exact ⟨E.map x, hx, E.tA (mem_univ x)⟩
end ahm
noncomputable def ak4.puncture
    {P B : l5.{u}} {W : Set B.carrier}
    (E : ak4 P B univ W) (b : ahm B)
    (hW : IsOpen W) (lC : b.map '' ball (0 : cZ) 2 ⊆ W) :
    ak4 P B (b.frV E hW lC).closedBallᶜ
      (W ∩ b.closedBallᶜ) where
  map := E.map
  inverse := E.inverse
  aoi := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨E.aoi.subset (mem_image_of_mem _ (mem_univ x)), ?_⟩
      simpa only [b.j9N E hW lC,
        mem_compl_iff, mem_preimage] using hx
    · intro hy
      refine ⟨E.inverse y, ?_, E.z7 hy.1⟩
      rw [b.j9N E hW lC]
      change E.map (E.inverse y) ∈ b.closedBallᶜ
      simpa only [E.z7 hy.1] using hy.2
  axZ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [b.j9N E hW lC]
      change E.map (E.inverse y) ∈ b.closedBallᶜ
      simpa only [E.z7 hy.1] using hy.2
    · intro hx
      refine ⟨E.map x, ⟨E.aoi.subset (mem_image_of_mem _ (mem_univ x)), ?_⟩,
        E.tA (mem_univ x)⟩
      simpa only [b.j9N E hW lC,
        mem_compl_iff, mem_preimage] using hx
  tA := fun x _ => E.tA (mem_univ x)
  z7 := fun _ hy => E.z7 hy.1
  agA := E.agA.mono (subset_univ _)
  yF := E.yF.mono inter_subset_left
namespace aAF
variable {n m : ℕ} {pieces : Fin n → l5.{u}}
  {sides : Fin m → l5.{u}} {X : l5.{u}}
noncomputable def j9O (D : aAF pieces X)
    (E : aAF sides X) (i : Fin n) (j : Fin m)
    (hsub : D.region i ⊆ E.region j) :
    ak4 (pieces i) (sides j) univ ((E.identify j).map ⁻¹' D.region i) :=
  (D.identify i).z56 (E.identify j) hsub
theorem qDU (D : aAF pieces X)
    (E : aAF sides X) (i : Fin n) (j : Fin m) :
    IsClopen ((E.identify j).map ⁻¹' D.region i) := by
  have hcont := (contMDiffOn_univ.mp (E.identify j).agA).continuous
  exact ⟨(D.by2 i).preimage hcont, (D.aKS i).preimage hcont⟩
end aAF
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ak4
variable {A C : l5.{u}} {U : Set A.carrier} {V : Set C.carrier}
  (E : ak4 A C U V) (T : TopologicalSpace.Opens C.carrier)
  (hVT : V ⊆ T) (y0 : T)
noncomputable def mze :
    ak4 A (C.opens T) U (Subtype.val ⁻¹' V) where
  map := T.liftMap y0 E.map
  inverse := E.inverse ∘ Subtype.val
  aoi := by
    change (T.liftMap y0 E.map '' U : Set T) = Subtype.val ⁻¹' V
    rw [T.qDh y0 E.map (fun _ hx => hVT
      (E.aoi.subset (mem_image_of_mem _ hx))), E.aoi]
  axZ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact E.axZ.subset (mem_image_of_mem _ hy)
    · intro hx
      have hmap := E.aoi.subset (mem_image_of_mem _ hx)
      exact ⟨⟨E.map x, hVT hmap⟩, hmap, E.tA hx⟩
  tA := by
    intro x hx
    change E.inverse (T.liftMap y0 E.map x).val = x
    rw [T.cDA y0 E.map (hVT
      (E.aoi.subset (mem_image_of_mem _ hx)))]
    exact E.tA hx
  z7 := by
    intro y hy
    apply Subtype.ext
    change (T.liftMap y0 E.map (E.inverse y.val)).val = y.val
    rw [T.cDA y0 E.map (by
      rw [E.z7 hy]
      exact y.property), E.z7 hy]
  agA := T.j9z y0 E.agA
    (fun _ hx => hVT (E.aoi.subset (mem_image_of_mem _ hx)))
  yF := E.yF.comp contMDiff_subtype_val.contMDiffOn
    (fun _ hx => hx)
theorem qEg {x : A.carrier} (hx : x ∈ U) :
    ((E.mze T hVT y0).map x).val = E.map x :=
  T.cDA y0 E.map (hVT (E.aoi.subset (mem_image_of_mem _ hx)))
end PoincareMT.ak4
namespace PoincareMT.l5
noncomputable def z6O (C : l5.{u})
    (T : TopologicalSpace.Opens C.carrier) (y0 : T) :
    ak4 (C.opens T) C univ T where
  map := Subtype.val
  inverse := T.liftMap y0 id
  aoi := by
    change Subtype.val '' (univ : Set T) = (T : Set C.carrier)
    ext x
    simp
  axZ := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    exact ⟨x.val, x.property, Subtype.ext (T.cDA y0 id x.property)⟩
  tA := by
    intro x _
    exact Subtype.ext (T.cDA y0 id x.property)
  z7 := fun _ hx => T.cDA y0 id hx
  agA := (C.z4Y T).contMDiffOn
  yF := T.j9z y0 contMDiff_id.contMDiffOn (mapsTo_id _)
end PoincareMT.l5
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
namespace aAF
variable {n : ℕ} {pieces : Fin n → l5.{u}}
  {C : l5.{u}}
theorem z7d (D : aAF pieces C)
    (hC : IsConnected (Set.univ : Set C.carrier)) (i : Fin n)
    (hi : (D.region i).Nonempty) : D.region i = Set.univ := by
  let : PreconnectedSpace C.carrier := ⟨hC.isPreconnected⟩
  exact IsClopen.eq_univ ⟨D.by2 i, D.aKS i⟩ hi
theorem z7e (D : aAF pieces C)
    (hC : IsConnected (Set.univ : Set C.carrier)) :
    ∃ i, Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (pieces i).carrier C.carrier ∞) := by
  obtain ⟨x, _⟩ := hC.nonempty
  have hx : x ∈ ⋃ i, D.region i := D.cover.symm ▸ Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have wD := D.z7d hC i ⟨x, hi⟩
  refine ⟨i, ⟨{
    toFun := (D.identify i).map
    invFun := (D.identify i).inverse
    left_inv := fun y => (D.identify i).tA (Set.mem_univ y)
    right_inv := ?_
    contMDiff_toFun := contMDiffOn_univ.mp (D.identify i).agA
    contMDiff_invFun := ?_ }⟩⟩
  · intro y
    apply (D.identify i).z7
    rw [wD]
    exact Set.mem_univ y
  · change ContMDiff (𝓡 3) (𝓡 3) ∞ (D.identify i).inverse
    apply contMDiffOn_univ.mp
    simpa only [wD] using (D.identify i).yF
end aAF
namespace M74
def bQC (C : l5.{u}) : Prop :=
  ∃ (n : ℕ) (pieces : Fin n → l5.{u}),
    Nonempty (aAF pieces C) ∧
      ∀ i, Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (pieces i).carrier aBi ∞)
namespace bQC
theorem qD4 {n : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}} (D : aAF pieces C)
    (aiE : ∀ i,
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (pieces i).carrier aBi ∞)) :
    bQC C :=
  ⟨n, pieces, ⟨D⟩, aiE⟩
theorem initial {n : ℕ} {pieces : Fin n → l5.{u}}
    {C : l5.{u}} (A : aAG pieces C)
    (aiE : ∀ i,
      Nonempty (Diffeomorph (𝓡 3) (𝓡 3) (pieces i).carrier aBi ∞)) :
    bQC A.initial :=
  qD4 A.disjoint_union aiE
theorem iKi {C : l5.{u}}
    (h : bQC C) (hC : IsConnected (Set.univ : Set C.carrier)) :
    Nonempty (Diffeomorph (𝓡 3) (𝓡 3) C.carrier aBi ∞) := by
  obtain ⟨n, pieces, ⟨D⟩, aiE⟩ := h
  obtain ⟨i, ⟨e⟩⟩ := D.z7e hC
  obtain ⟨d⟩ := aiE i
  exact ⟨e.symm.trans d⟩
end bQC
end M74
end PoincareMT
end
section
universe u
namespace PoincareMT
def j9w : Prop :=
  ∀ {n : ℕ} (pieces : Fin n → l5.{u})
    (C : l5.{u})
    (_I : qnj pieces C),
    Nonempty (moN C)
end PoincareMT
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology
theorem zYQ
    {N : Nat} (hN : 3 < N) {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Qa Real (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : ContMDiff (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p)) :
    ∃ (I : Type) (_ : PartialOrder I) (_ : Fintype I),
      Nonempty ((aJm I).space ≃ₜ M) ∧
        ∀ t ∈ (aJm I).faces, t.card ≤ 4 := by
  classical
  let L : Real := N + 1
  let b : Real := brC N (N - 4)
  let eta : Real := b / (4 * L * (2 : Real) ^ (N + 1))
  let C : Real := 96 * L ^ 2 / b * ((1 + eta⁻¹) ^ 4 - 1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := by
    dsimp [b, brC, b2R, dWO]
    positivity
  have jh : 0 < eta := by dsimp [eta]; positivity
  have aoK : 0 ≤ (1 + eta⁻¹) ^ 4 - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (inv_nonneg.mpr jh.le)))
  have hC : 0 ≤ C := mul_nonneg (by positivity) aoK
  let eps : Real := min (b / (1000 * L)) (1 / (2 * (C + 1)))
  have oQ : 0 < eps := by dsimp [eps]; positivity
  let epsilon : NNReal := ⟨eps, oQ.le⟩
  have hepsilon : 0 < epsilon := oQ
  have zYR : (epsilon : Real) ≤ brC N (N - 4) / (1000 * (N + 1)) :=
    min_le_left _ _
  have aB6 :
      96 * (N + 1 : Real) ^ 2 * (epsilon : Real) / brC N (N - 4) *
        ((1 + (brC N (N - 4) /
          (4 * (N + 1 : Real) * (2 : Real) ^ (N + 1)))⁻¹) ^ 4 - 1) ≤
            ((1 / 2 : NNReal) : Real) := by
    have zYS : eps * (2 * (C + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity : (0 : Real) < 2 * (C + 1))).mp (min_le_right _ _)
    change 96 * L ^ 2 * eps / b * ((1 + eta⁻¹) ^ 4 - 1) ≤ (1 / 2 : Real)
    calc
      96 * L ^ 2 * eps / b * ((1 + eta⁻¹) ^ 4 - 1) = eps * C := by dsimp [C]; ring
      _ ≤ 1 / 2 := by nlinarith
  obtain ⟨r, hr, hc, hnormal⟩ := zYT e hs he hi
  obtain ⟨G, hG⟩ := zYU hN e hs he hi epsilon hepsilon
    zYR (r / (10 * L)) (by positivity)
  have jg : 2 * (N + 1 : Real) * G.h < r := by
    have h := (lt_div_iff₀ (by positivity : (0 : Real) < 10 * L)).mp hG
    have hpos := mul_pos hL G.h_pos
    change 2 * L * G.h < r
    nlinarith
  refine ⟨G.bDI, inferInstance, inferInstance,
    ⟨G.zYV hs r hc hnormal jg (1 / 2) (by norm_num) aB6⟩,
    G.zYW⟩
end Poincare.Topology
end
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace aeO
private theorem r2P {c w : ℝ} {i j : Bool} (hij : i ≠ j) :
    Disjoint (e60 c w i) (dK9 c w j) := by
  apply disjoint_left.mpr
  intro x hx hy
  cases i <;> cases j <;> simp_all [e60, dK9] <;> linarith
private theorem r2Q {c w s : ℝ} {i j : Bool}
    (hij : i ≠ j) (hs : 0 ≤ s)
    (hmem : (if i then s else -s) + c ∈ dK9 c w j) : s = 0 := by
  cases i <;> cases j <;> simp_all [dK9] <;> linarith
universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
  {r : M → ℝ} {p : M}
variable (P : aeO r p)
theorem jlT {i j : Bool × Bool} (hij : i ≠ j) :
    Disjoint (P.ab0 i) (P.a3F j) := by
  apply disjoint_left.mpr
  rintro _ ⟨q, hq, rfl⟩ ⟨v, hv, heq⟩
  have he := P.bxL.injOn (P.e61 j hv)
    (P.e61 i (P.kzU i hq)) heq
  subst v
  have hne : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
    by_contra! h
    exact hij (Prod.ext h.1 h.2)
  rcases hne with hne | hne
  · exact disjoint_left.mp (r2P hne) hq.1 hv.1
  · exact disjoint_left.mp (r2P hne) hq.2 hv.2
def a7B (i : Bool × Bool) (ε : ℝ) : Set M :=
  (fun t => P.aBb i (t, 0)) '' Icc (0 : ℝ) ε
def a7C (i : Bool × Bool) (ε : ℝ) : Set M :=
  (fun t => P.aBb i (0, t)) '' Icc (0 : ℝ) ε
theorem nxe (i : Bool × Bool) {ε : ℝ} (hε : 0 ≤ ε) : p ∈ P.a7B i ε :=
  ⟨0, ⟨le_rfl, hε⟩, P.c8m i⟩
theorem adLs (i : Bool × Bool) {ε : ℝ} (hε : 0 ≤ ε) : p ∈ P.a7C i ε :=
  ⟨0, ⟨le_rfl, hε⟩, P.c8m i⟩
theorem jlV {i j : Bool × Bool} (hij : i.1 = j.1) (ε : ℝ) :
    P.a7B i ε = P.a7B j ε := by
  unfold a7B
  congr 1
  funext t
  change P.bxL (aey P.center i (t, 0)) =
    P.bxL (aey P.center j (t, 0))
  simp only [awP, hij, neg_zero, ite_self]
theorem jlX {i j : Bool × Bool} (hij : i.2 = j.2) (ε : ℝ) :
    P.a7C i ε = P.a7C j ε := by
  unfold a7C
  congr 1
  funext t
  change P.bxL (aey P.center i (0, t)) =
    P.bxL (aey P.center j (0, t))
  simp only [awP, hij, neg_zero, ite_self]
theorem hq7 {i j : Bool × Bool} {ε : ℝ}
    (hij : i.1 ≠ j.1) (hε : ε ≤ P.width) :
    P.a7B i ε ∩ P.a3F j ⊆ {p} := by
  rintro _ ⟨⟨s, hs, rfl⟩, v, hv, heq⟩
  have hq : (s, (0 : ℝ)) ∈ Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width :=
    ⟨⟨hs.1, hs.2.trans hε⟩, le_rfl, P.anr.le⟩
  have hsource := (P.dNZ i hq).2
  have hvq := P.bxL.injOn (P.e61 j hv) hsource heq
  change v = aey P.center i (s, 0) at hvq
  rw [hvq] at hv
  have hs0 : s = 0 := r2Q hij hs.1
    (by simpa only [awP] using hv.1)
  rw [hs0]
  exact P.c8m i
theorem hq9 {i j : Bool × Bool} {ε : ℝ}
    (hij : i.2 ≠ j.2) (hε : ε ≤ P.width) :
    P.a7C i ε ∩ P.a3F j ⊆ {p} := by
  rintro _ ⟨⟨s, hs, rfl⟩, v, hv, heq⟩
  have hq : ((0 : ℝ), s) ∈ Icc (0 : ℝ) P.width ×ˢ Icc (0 : ℝ) P.width :=
    ⟨⟨le_rfl, P.anr.le⟩, hs.1, hs.2.trans hε⟩
  have hsource := (P.dNZ i hq).2
  have hvq := P.bxL.injOn (P.e61 j hv) hsource heq
  change v = aey P.center i (0, s) at hvq
  rw [hvq] at hv
  have hs0 : s = 0 := r2Q hij hs.1
    (by simpa only [awP] using hv.2)
  rw [hs0]
  exact P.c8m i
theorem adLt {ε : ℝ} (hε : 0 ≤ ε) (oT : ε ≤ P.width)
    (S : Bool × Bool → Set M)
    (hclosed : ∀ i, S i ⊆ P.a3F i)
    (fq : ∀ i, S i ⊆ P.ab0 i ∪ (P.a7B i ε ∪ P.a7C i ε))
    (fO : ∀ i, P.a7B i ε ⊆ S i)
    (kJ : ∀ i, P.a7C i ε ⊆ S i)
    {i j : Bool × Bool} (hij : i ≠ j) :
    (i.1 = j.1 → S i ∩ S j = P.a7B i ε) ∧
    (i.2 = j.2 → S i ∩ S j = P.a7C i ε) ∧
    (i.1 ≠ j.1 → i.2 ≠ j.2 → S i ∩ S j = {p}) := by
  have mJ {z : M} (hz : z ∈ S i ∩ S j) :
      z ∈ P.a7B i ε ∪ P.a7C i ε := by
    rcases fq i hz.1 with h | h
    · exact (disjoint_left.mp (P.jlT hij) h (hclosed j hz.2)).elim
    · exact h
  have hp (k : Bool × Bool) : p ∈ S k := fO k (P.nxe k hε)
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hne : i.2 ≠ j.2 := fun h => hij (Prod.ext heq h)
    apply Subset.antisymm
    · intro z hz
      rcases mJ hz with h | h
      · exact h
      · have hz0 := P.hq9 hne oT ⟨h, hclosed j hz.2⟩
        exact mem_singleton_iff.mp hz0 ▸ P.nxe i hε
    · intro z hz
      exact ⟨fO i hz, fO j ((P.jlV heq ε) ▸ hz)⟩
  · intro heq
    have hne : i.1 ≠ j.1 := fun h => hij (Prod.ext h heq)
    apply Subset.antisymm
    · intro z hz
      rcases mJ hz with h | h
      · have hz0 := P.hq7 hne oT ⟨h, hclosed j hz.2⟩
        exact mem_singleton_iff.mp hz0 ▸ P.adLs i hε
      · exact h
    · intro z hz
      exact ⟨kJ i hz, kJ j ((P.jlX heq ε) ▸ hz)⟩
  · intro hne₁ hne₂
    apply Subset.antisymm
    · intro z hz
      rcases mJ hz with h | h
      · exact P.hq7 hne₁ oT ⟨h, hclosed j hz.2⟩
      · exact P.hq9 hne₂ oT ⟨h, hclosed j hz.2⟩
    · rintro z rfl
      exact ⟨hp i, hp j⟩
theorem adLu (S : Bool × Bool → Set M)
    (iJ : ∀ i, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ∩ P.a3F i ⊆ S i) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ ⋃ i, S i := by
  choose V hV hpV hsub using iJ
  refine ⟨P.bcU ∩ ⋂ i, V i,
    P.ghz.inter (isOpen_iInter_of_finite hV),
    ⟨P.eld, mem_iInter.mpr hpV⟩, ?_⟩
  intro z hz
  have hzP := P.dK7 hz.1
  rw [← P.nxd] at hzP
  obtain ⟨i, hi⟩ := mem_iUnion.mp hzP
  exact mem_iUnion.mpr ⟨i, hsub i ⟨mem_iInter.mp hz.2 i, hi⟩⟩
end aeO
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Topology Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
namespace aeO
universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
  {r : M → ℝ} {p : M}
private theorem adMn
    (P : aeO r p) (i : Bool × Bool) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) P.width ×ˢ Ioo (0 : ℝ) P.width) :
    P.aBb i q ∈ P.ab0 i := by
  refine ⟨aey P.center i q, ?_, rfl⟩
  rw [awP]
  rcases i with ⟨i, j⟩
  cases i <;> cases j <;> constructor <;>
    dsimp [i8E, e60] <;> constructor <;>
    linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
variable [IsManifold (𝓡 2) ∞ M]
private theorem adMo
    (P : aeO r p) (i : Bool × Bool) (x : M)
    (lC : P.a3F i ⊆ (chartAt (Qa ℝ (Fin 2)) x).source) :
    ∃ δ > 0, δ ≤ P.width ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∃ F : Qb (ℝ × ℝ) (Qa ℝ (Fin 2)),
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source ∧
        F.target ⊆ (chartAt (Qa ℝ (Fin 2)) x).target ∧
        Qd ℝ ∞ F F.source ∧ Qd ℝ ∞ F.symm F.target ∧
        (∀ s ∈ Icc (0 : ℝ) ε, (chartAt (Qa ℝ (Fin 2)) x).symm
          (F (s, 0)) = P.aBb i (s, 0)) ∧
        (∀ t ∈ Icc (0 : ℝ) ε, (chartAt (Qa ℝ (Fin 2)) x).symm
          (F (0, t)) = P.aBb i (0, t)) ∧
        (∀ t : ℝ, F (t * ε, (1 - t) * ε) =
          (1 - t) • chartAt (Qa ℝ (Fin 2)) x (P.aBb i (0, ε)) +
          t • chartAt (Qa ℝ (Fin 2)) x (P.aBb i (ε, 0))) ∧
        (chartAt (Qa ℝ (Fin 2)) x).symm ''
          (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}) ⊆ P.a3F i ∧
        (chartAt (Qa ℝ (Fin 2)) x).symm ''
          (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}) ⊆
          P.ab0 i ∪ P.aBb i ''
            ((Icc (0 : ℝ) ε ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) ε)) ∧
        ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ∩ P.a3F i ⊆
          (chartAt (Qa ℝ (Fin 2)) x).symm ''
            (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}) := by
  let c := chartAt (Qa ℝ (Fin 2)) x
  let A := P.aBb i
  let S := Ioo (-P.width) P.width ×ˢ Ioo (-P.width) P.width
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  let H := (P.ghE x i).restrOpen S hS
  have hH0 : (0 : ℝ × ℝ) ∈ H.source := by
    refine ⟨P.adLx x i lC ?_, ?_⟩
    · exact ⟨⟨le_rfl, P.anr.le⟩, ⟨le_rfl, P.anr.le⟩⟩
    · exact ⟨⟨neg_lt_zero.mpr P.anr, P.anr⟩,
        ⟨neg_lt_zero.mpr P.anr, P.anr⟩⟩
  have hH : Qd ℝ ∞ H H.source :=
    (P.adLz x i).mono (fun _ hz => hz.1)
  have hHI : Qd ℝ ∞ H.symm H.target :=
    (P.adLA x i).mono (fun _ hz => hz.1)
  have gDY : H.target ⊆ c.target := fun _ hz => hz.1.1
  have nxo (q : ℝ × ℝ) : H q = c (A q) := rfl
  have hHp : H 0 = c p := P.adLy x i
  obtain ⟨ρ, hρ, adJ⟩ := oE9 H hH0 hH hHI
  let δ := min ρ P.width
  have hδ : 0 < δ := lt_min hρ P.anr
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro ε hε hεδ
  have hερ : ε < ρ := hεδ.trans_le (min_le_left _ _)
  have nxp : ε < P.width := hεδ.trans_le (min_le_right _ _)
  have cQ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ε) : |s| < ρ := by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt hερ
  have aek {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ε) : s ∈ Icc (0 : ℝ) P.width :=
    ⟨hs.1, hs.2.trans nxp.le⟩
  obtain ⟨F, hsource, htarget, hF, hFI, fO, kJ, ahd, hsign, aus, V,
    hVopen, hVp, bP9, bV6⟩ := adJ ε hε hερ
  have a1l {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ε) : c.symm (F (s, 0)) = A (s, 0) := by
    rw [fO s (cQ hs), nxo]
    exact c.left_inv (lC (by
      rw [← P.g2v i]
      exact mem_image_of_mem A ⟨aek hs, ⟨le_rfl, P.anr.le⟩⟩))
  have bVN {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ε) : c.symm (F (0, t)) = A (0, t) := by
    rw [kJ t (cQ ht), nxo]
    exact c.left_inv (lC (by
      rw [← P.g2v i]
      exact mem_image_of_mem A ⟨⟨le_rfl, P.anr.le⟩, aek ht⟩))
  refine ⟨F, hsource, htarget.trans gDY, hF, hFI,
    fun _ hs => a1l hs, fun _ ht => bVN ht, ahd, ?_, ?_, ?_⟩
  · rintro z ⟨w, hw, rfl⟩
    obtain ⟨q, ⟨hqH, hqpos⟩, rfl⟩ := aus hw
    have hcq : A q ∈ c.source := by simpa [A] using hqH.1.2
    change c.symm (H q) ∈ P.a3F i
    rw [nxo, c.left_inv hcq, ← P.g2v i]
    exact mem_image_of_mem A
      ⟨⟨hqpos.1, hqH.2.1.2.le⟩, ⟨hqpos.2, hqH.2.2.2.le⟩⟩
  · rintro z ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    have hq₁ : q.1 ∈ Icc (0 : ℝ) ε := ⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩
    have hq₂ : q.2 ∈ Icc (0 : ℝ) ε := ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩
    by_cases hq1 : q.1 = 0
    · apply Or.inr
      refine ⟨(0, q.2), Or.inr ⟨rfl, hq₂⟩, ?_⟩
      have he : q = (0, q.2) := Prod.ext hq1 rfl
      rw [he]
      exact (bVN hq₂).symm
    by_cases hq2 : q.2 = 0
    · apply Or.inr
      refine ⟨(q.1, 0), Or.inl ⟨hq₁, rfl⟩, ?_⟩
      have he : q = (q.1, 0) := Prod.ext rfl hq2
      rw [he]
      exact (a1l hq₁).symm
    have hwH : F q ∈ H.target := htarget (F.map_source (hsource hq))
    have hvH := H.map_target hwH
    have hv₁ : 0 < (H.symm (F q)).1 :=
      (hsign q.1 q.2 (cQ hq₁) (cQ hq₂)).1.1.mpr (lt_of_le_of_ne hq.1 (Ne.symm hq1))
    have hv₂ : 0 < (H.symm (F q)).2 :=
      (hsign q.1 q.2 (cQ hq₁) (cQ hq₂)).2.1.mpr (lt_of_le_of_ne hq.2.1 (Ne.symm hq2))
    have adMp : A (H.symm (F q)) ∈ c.source := by simpa [A] using hvH.1.2
    have he : A (H.symm (F q)) = c.symm (F q) := by
      calc
        _ = c.symm (c (A (H.symm (F q)))) := (c.left_inv adMp).symm
        _ = c.symm (H (H.symm (F q))) := rfl
        _ = c.symm (F q) := congrArg c.symm (H.right_inv hwH)
    apply Or.inl
    rw [← he]
    exact adMn P i
      ⟨⟨hv₁, hvH.2.1.2⟩, ⟨hv₂, hvH.2.2.2⟩⟩
  · refine ⟨c.symm '' V, c.symm.isOpen_image_of_subset_source hVopen
      (bP9.trans gDY), ?_, ?_⟩
    · exact ⟨H 0, hVp, by rw [hHp, c.left_inv (lC (P.r2M i))]⟩
    · rintro z ⟨⟨w, hw, rfl⟩, hz⟩
      have hwH : w ∈ H.target := bP9 hw
      have afR : w ∈ H '' (H.source ∩ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) := by
        rw [← P.g2v i] at hz
        obtain ⟨q, hq, heq⟩ := hz
        have hinv : H.symm w = q := by
          change A.symm (c.symm w) = q
          rw [← heq, A.left_inv (P.dNZ i hq)]
        refine ⟨H.symm w, ⟨H.map_target hwH, ?_⟩, H.right_inv hwH⟩
        rw [hinv]
        exact ⟨hq.1.1, hq.2.1⟩
      exact ⟨w, bV6 ⟨hw, afR⟩, rfl⟩
variable [T2Space M]
theorem adMq
    (P : aeO r p) (i : Bool × Bool) (x : M)
    (lC : P.a3F i ⊆ (chartAt (Qa ℝ (Fin 2)) x).source) :
    ∃ δ > 0, δ ≤ P.width ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < δ →
      ∃ (F : Qb (ℝ × ℝ) (Qa ℝ (Fin 2)))
        (C : Qb (Qa ℝ (Fin 2)) M) (face : auq M),
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} ⊆ F.source ∧
        F.target ⊆ (chartAt (Qa ℝ (Fin 2)) x).target ∧
        Qd ℝ ∞ F F.source ∧ Qd ℝ ∞ F.symm F.target ∧
        (∀ s ∈ Icc (0 : ℝ) ε, F (s, 0) =
          chartAt (Qa ℝ (Fin 2)) x (P.aBb i (s, 0))) ∧
        (∀ t ∈ Icc (0 : ℝ) ε, F (0, t) =
          chartAt (Qa ℝ (Fin 2)) x (P.aBb i (0, t))) ∧
        (∀ t : ℝ, F ((1 - t) * ε, t * ε) =
          (1 - t) • F (ε, 0) + t • F (0, ε)) ∧
        (∀ z, C z = (chartAt (Qa ℝ (Fin 2)) x).symm
          (F (m8 z))) ∧
        convexHull ℝ (range (afS hε)) ⊆ C.source ∧
        C.target ⊆ (chartAt (Qa ℝ (Fin 2)) x).source ∧
        Qc (𝓡 2) (𝓡 2) ∞ C C.source ∧
        Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target ∧
        face.map = C ∧ face.source = convexHull ℝ (range (afS hε)) ∧
        face.carrier = C '' convexHull ℝ (range (afS hε)) ∧
        face.carrier = (chartAt (Qa ℝ (Fin 2)) x).symm ''
          (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}) ∧
        InjOn face.map face.source ∧
        (∀ k : Fin 3, (face.boundary k).map = C ∘
          adz (afS hε (k.succAbove 0))
            (afS hε (k.succAbove 1))) ∧
        (∀ k, InjOn (face.boundary k).map (Icc (0 : ℝ) 1)) ∧
        (∀ t : ℝ, (face.boundary 0).map t =
          (chartAt (Qa ℝ (Fin 2)) x).symm
            ((1 - t) • chartAt (Qa ℝ (Fin 2)) x (P.aBb i (ε, 0)) +
              t • chartAt (Qa ℝ (Fin 2)) x (P.aBb i (0, ε)))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (face.boundary 1).map t = P.aBb i (0, t * ε)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (face.boundary 2).map t = P.aBb i (t * ε, 0)) ∧
        (face.boundary 0).map '' Icc (0 : ℝ) 1 =
          (chartAt (Qa ℝ (Fin 2)) x).symm '' affineSegment ℝ
            (chartAt (Qa ℝ (Fin 2)) x (P.aBb i (ε, 0)))
            (chartAt (Qa ℝ (Fin 2)) x (P.aBb i (0, ε))) ∧
        (face.boundary 1).map '' Icc (0 : ℝ) 1 =
          P.aBb i '' ({0} ×ˢ Icc (0 : ℝ) ε) ∧
        (face.boundary 2).map '' Icc (0 : ℝ) 1 =
          P.aBb i '' (Icc (0 : ℝ) ε ×ˢ {0}) ∧
        face.carrier ⊆ P.a3F i ∧
        face.carrier ⊆ P.ab0 i ∪ P.aBb i ''
          ((Icc (0 : ℝ) ε ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) ε)) ∧
        ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ∩ P.a3F i ⊆ face.carrier := by
  let c := chartAt (Qa ℝ (Fin 2)) x
  let A := P.aBb i
  obtain ⟨δ, hδ, nxq, adJ⟩ := adMo P i x lC
  refine ⟨δ, hδ, nxq, ?_⟩
  intro ε hε hεδ
  obtain ⟨F, bLS, daR, hF, hFI, fO, kJ, ahd, aus, aQm,
    V, hVopen, hVp, bV6⟩ := adJ ε hε hεδ
  have kz3 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) ε) :
      F (s, 0) = c (A (s, 0)) := by
    have hsF : (s, (0 : ℝ)) ∈ F.source := bLS ⟨hs.1, le_rfl, by simpa using hs.2⟩
    exact (c.right_inv (daR (F.map_source hsF))).symm.trans (congrArg c (fO s hs))
  have kz4 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) ε) :
      F (0, t) = c (A (0, t)) := by
    have htF : ((0 : ℝ), t) ∈ F.source := bLS ⟨le_rfl, ht.1, by simpa using ht.2⟩
    exact (c.right_inv (daR (F.map_source htF))).symm.trans (congrArg c (kJ t ht))
  have nxr (t : ℝ) : F ((1 - t) * ε, t * ε) =
      (1 - t) • F (ε, 0) + t • F (0, ε) := by
    rw [kz3 ε (right_mem_Icc.mpr hε.le), kz4 ε (right_mem_Icc.mpr hε.le)]
    have h := ahd (1 - t)
    rw [show 1 - (1 - t) = t by ring, add_comm] at h
    exact h
  let L := m8
  let G := L.toHomeomorph.toOpenPartialHomeomorph.trans F
  let C := G.trans c.symm
  have hG : Qd ℝ ∞ G G.source :=
    hF.comp L.contDiff.contDiffOn (fun _ hz => hz.2)
  have hGI : Qd ℝ ∞ G.symm G.target :=
    L.symm.contDiff.comp_contDiffOn (hFI.mono (fun _ hz => hz.1))
  have hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source :=
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := x)).comp
      (hG.contMDiffOn.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hCI : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target :=
    hGI.contMDiffOn.comp
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x)).mono (fun _ hz => hz.1))
      (fun _ hz => hz.2)
  have bXX : C.target ⊆ c.source := fun _ hz => hz.1
  have hsub : convexHull ℝ (range (afS hε)) ⊆ C.source := by
    intro z hz
    have hzF : L z ∈ F.source := bLS ((erB hε z).mp hz)
    exact ⟨⟨mem_univ _, hzF⟩, daR (F.map_source hzF)⟩
  have ejd : C '' convexHull ℝ (range (afS hε)) ⊆ c.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact bXX (C.map_source (hsub hz))
  obtain ⟨face, hmap, hsource, o7, hinj, fq⟩ :=
    h9C C hC hCI (afS hε) hsub x ejd
  have ad7 : L '' convexHull ℝ (range (afS hε)) =
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε} := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (erB hε z).mp hz
    · intro hq
      refine ⟨L.symm q, (erB hε _).mpr ?_, L.apply_symm_apply q⟩
      exact hq
  have dTq : face.carrier = c.symm ''
      (F '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ ε}) := by
    rw [o7, ← ad7, image_image, image_image]
    rfl
  have jg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * ε ∈ Icc (0 : ℝ) ε :=
    ⟨mul_nonneg ht.1 hε.le, by simpa using mul_le_mul_of_nonneg_right ht.2 hε.le⟩
  have fxH (t : ℝ) : (face.boundary 0).map t =
      c.symm ((1 - t) • c (A (ε, 0)) + t • c (A (0, ε))) := by
    rw [fq]
    change c.symm (F (L (adz !₂[ε, 0] !₂[0, ε] t))) = _
    have harg : L (adz !₂[ε, 0] !₂[0, ε] t) = ((1 - t) * ε, t * ε) := by
      ext <;> simp [L, i8B, adz]
      ring
    rw [harg]
    have h := ahd (1 - t)
    rw [show 1 - (1 - t) = t by ring, add_comm] at h
    exact congrArg c.symm h
  have gsd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (face.boundary 1).map t = A (0, t * ε) := by
    rw [fq]
    change c.symm (F (L (adz !₂[0, 0] !₂[0, ε] t))) = _
    have harg : L (adz !₂[0, 0] !₂[0, ε] t) = (0, t * ε) := by
      ext <;> simp [L, i8B, adz]
    rw [harg]
    exact kJ _ (jg t ht)
  have r3c (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (face.boundary 2).map t = A (t * ε, 0) := by
    rw [fq]
    change c.symm (F (L (adz !₂[0, 0] !₂[ε, 0] t))) = _
    have harg : L (adz !₂[0, 0] !₂[ε, 0] t) = (t * ε, 0) := by
      ext <;> simp [L, i8B, adz]
    rw [harg]
    exact fO _ (jg t ht)
  have r3d : (fun t : ℝ => t * ε) '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) ε := by
    simpa using image_mul_right_Icc' (0 : ℝ) 1 hε
  refine ⟨F, C, face, bLS, daR, hF, hFI, kz3, kz4,
    nxr, fun _ => rfl, hsub, bXX, hC, hCI,
    hmap, hsource, o7, dTq, hinj, fq, ?_, fxH, gsd, r3c,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u hu v hv huv
    let a := afS hε (k.succAbove 0)
    let b := afS hε (k.succAbove 1)
    have acW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : adz a b t ∈ C.source := by
      apply hsub
      apply segment_subset_convexHull (mem_range_self (k.succAbove 0))
        (mem_range_self (k.succAbove 1))
      convert lineMap_mem_segment ℝ a b ht using 1
      simp [adz, AffineMap.lineMap_apply, add_comm]
    have hab : b - a ≠ 0 := by
      intro h
      have he := (afS hε).ind.injective (sub_eq_zero.mp h)
      have h10 : (1 : Fin 2) = 0 := Fin.succAbove_right_injective he
      norm_num at h10
    rw [fq] at huv
    have heq := C.injOn (acW u hu) (acW v hv) huv
    exact smul_left_injective ℝ hab (add_left_cancel heq)
  · rw [affineSegment, image_image]
    apply image_congr
    intro t _
    rw [fxH]
    exact congrArg c.symm (AffineMap.lineMap_apply_module (c (A (ε, 0))) (c (A (0, ε))) t).symm
  · rw [singleton_prod, ← r3d, image_image, image_image]
    exact image_congr gsd
  · rw [prod_singleton, ← r3d, image_image, image_image]
    exact image_congr r3c
  · rw [dTq]
    exact aus
  · rw [dTq]
    exact aQm
  · exact ⟨V, hVopen, hVp, dTq.symm ▸ bV6⟩
end aeO
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Qa ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
variable (D : afO (M := M))
omit [T2Space M] in
theorem nxK (a : D.ajr) (t : ℝ) :
    D.e63 a t ∈ (chartAt (Qa ℝ (Fin 2)) (a.1.1 : M)).target :=
  D.closedBall_subset_target a.1.1 a.1.1.property (sphere_subset_closedBall
    (fAl _ (D.radius_pos a.1.1 a.1.1.property).le _ _))
omit [T2Space M] in
theorem c8n (a : D.ajr) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (D.edge a.1 a.2).map := by
  have heq : (D.edge a.1 a.2).map =
      (chartAt (Qa ℝ (Fin 2)) (a.1.1 : M)).symm ∘ D.e63 a :=
    funext (D.kAf a)
  rw [heq]
  exact (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := (a.1.1 : M))).comp_contMDiff
    (D.r3Z a).contMDiff (D.nxK a)
omit [T2Space M] in
theorem n2S (a : D.ajr) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge a.1 a.2).map t) := by
  have heq : (D.edge a.1 a.2).map =
      (chartAt (Qa ℝ (Fin 2)) (a.1.1 : M)).symm ∘ D.e63 a :=
    funext (D.kAf a)
  rw [heq, mfderiv_comp t
    ((mdifferentiable_chart (I := 𝓡 2) (a.1.1 : M)).mdifferentiableAt_symm
      (D.nxK a t))
    ((D.r3Z a).differentiable (by simp) t).mdifferentiableAt,
    mfderiv_eq_fderiv]
  apply ((mdifferentiable_chart (I := 𝓡 2) (a.1.1 : M)).symm.mfderiv_injective
    (D.nxK a t)).comp
  change Function.Injective (fderiv ℝ (D.e63 a) t)
  intro u v huv
  rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at huv
  exact smul_left_injective ℝ (D.adNX a t) huv
omit [T2Space M] in
theorem nxH (a : D.ajr)
    (C : Qb (Qa ℝ (Fin 2)) M)
    (aHi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target) :
    Qd ℝ ∞ (C.symm ∘ (D.edge a.1 a.2).map)
      ((D.edge a.1 a.2).map ⁻¹' C.target) :=
  (aHi.comp (D.c8n a).contMDiffOn (fun _ ht => ht)).contDiffOn
omit [T2Space M] in
theorem r3X (a : D.ajr)
    (C : Qb (Qa ℝ (Fin 2)) M)
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    {t : ℝ} (ht : (D.edge a.1 a.2).map t ∈ C.target) :
    deriv (C.symm ∘ (D.edge a.1 a.2).map) t ≠ 0 := by
  have hdiff : C.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hC.mdifferentiableOn (by simp), aHi.mdifferentiableOn (by simp)⟩
  have hinj : Function.Injective (fderiv ℝ (C.symm ∘ (D.edge a.1 a.2).map) t) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp t (hdiff.symm.mdifferentiableAt ht)
      ((D.c8n a).mdifferentiable (by simp) t)]
    exact (hdiff.symm.mfderiv_injective ht).comp (D.n2S a t)
  intro hzero
  have heq : (fderiv ℝ (C.symm ∘ (D.edge a.1 a.2).map) t) 1 =
      (fderiv ℝ (C.symm ∘ (D.edge a.1 a.2).map) t) 0 := by
    simp only [fderiv_apply_one_eq_deriv, hzero, map_zero]
  exact one_ne_zero (hinj heq)
end afO
end PoincareMT.Topology.Surface
end
