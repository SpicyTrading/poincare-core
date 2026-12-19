/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Order.WellFounded
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homeomorph.Quotient
import PoincareCore.Part143
import PoincareCore.Part144
import PoincareCore.Part146
import PoincareCore.Part145
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => DecidableEq
local notation:max "Qf" => EuclideanSpace
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => IsLocalDiffeomorphAt
local notation:max "Qi" => ContMDiffOn
local notation:max "Qj" => Continuous
local notation:max "Qk" => StrictAnti
local notation:max "Ql" => IsCompact
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
section Limit
variable {J : Set ℝ} (L : akC.{u} J)
private local instance : Qd L.carrier.carrier := L.carrier.topologicalSpace
private local instance : ChartedSpace E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance : IsManifold (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem jO2
    (q : L.rS.carrier) {s : ℝ} (hs : s ∈ J) {y : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) q).target) :
    ContDiffAt ℝ ∞ (bJq L q s) y := by
  apply ContDiffAt.a77
  intro a b
  have h := (L.flow.dSp q a b).comp
    (s := (extChartAt (𝓡 3) q).target)
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨hs, hz⟩)
  exact h.contDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)
end Limit
variable {M : Type u} [Qd M]
  [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  [T3Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
theorem lMU
    {J : Set ℝ} {L : akC.{u} J}
    {origin scale : ℝ} {K : Set ℝ} {U : Set L.rS.carrier}
    (e : abI (aza R) L.rS origin scale K U)
    (hU : IsOpen U) (hK : IsPreconnected K) {s : ℝ} (hs : s ∈ K)
    (q : L.rS.carrier) {y : E₃}
    (hy : y ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm y ∈ U) :
    ContDiffAt ℝ ∞ (bJp e q s) y :=
  ContDiffAt.a77 (fun a b =>
    psZ R e hU hK hs q a b hy)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Rounding.iIE
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem mtm
    (a : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (f : E2 → S2) {x : E2} (hx : x ∈ ball 0 1)
    (hfl : Qh (𝓡 2) (𝓡 2) ∞ f x) :
    ∃ W : Set E3, IsOpen W ∧ a (f x) ∈ W ∧
      W ∩ (a '' sphere 0 1) ⊆ (fun y => a (f y)) '' ball (0 : E2) 1 := by
  obtain ⟨e, hxe, heq⟩ := hfl
  let V := e.toOpenPartialHomeomorph '' (e.source ∩ ball (0 : E2) 1)
  have hVo : IsOpen V :=
    e.toOpenPartialHomeomorph.isOpen_image_source_inter isOpen_ball
  obtain ⟨T, hTo, hT⟩ :=
    (Topology.IsInducing.isOpen_iff (f := (Subtype.val : S2 → E3))
      Topology.IsEmbedding.subtypeVal.isInducing).mp hVo
  have hfx : (f x : E3) ∈ T := by
    change f x ∈ Subtype.val ⁻¹' T
    rw [hT]
    exact ⟨x, ⟨hxe, hx⟩, (heq hxe).symm⟩
  refine ⟨a '' T, a.toHomeomorph.isOpenMap T hTo, mem_image_of_mem a hfx, ?_⟩
  rintro z ⟨⟨y, hyT, hyz⟩, ⟨w, hw, hwz⟩⟩
  have hwy : w = y := a.injective (hwz.trans hyz.symm)
  subst w
  have hyV : (⟨y, hw⟩ : S2) ∈ V := by
    rw [← hT]
    exact hyT
  obtain ⟨t, ⟨hte, ht⟩, het⟩ := hyV
  refine ⟨t, ht, ?_⟩
  have hft : (f t : E3) = y := congrArg Subtype.val ((heq hte).trans het)
  change a (f t) = z
  rw [hft, hyz]
theorem qtK
    (a b : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (f g : E2 → S2) {x : E2} (hx : x ∈ ball 0 1)
    (hfl : Qh (𝓡 2) (𝓡 2) ∞ f x)
    (hgl : Qh (𝓡 2) (𝓡 2) ∞ g x)
    (hag : ∀ y ∈ closedBall (0 : E2) 1, a (f y) = b (g y)) :
    ∃ W : Set E3, IsOpen W ∧ a (f x) ∈ W ∧
      W ∩ (a '' sphere 0 1) = W ∩ (b '' sphere 0 1) ∧
      W ∩ (a '' sphere 0 1) ⊆ (fun y => a (f y)) '' ball (0 : E2) 1 := by
  obtain ⟨V, hVo, hxV, hV⟩ := mtm a f hx hfl
  obtain ⟨T, hTo, hxT, hT⟩ := mtm b g hx hgl
  refine ⟨V ∩ T, hVo.inter hTo,
    ⟨hxV, hag x (ball_subset_closedBall hx) ▸ hxT⟩, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro z ⟨hzW, hzA⟩
      obtain ⟨y, hy, rfl⟩ := hV ⟨hzW.1, hzA⟩
      refine ⟨hzW, ?_⟩
      change a (f y) ∈ b '' sphere 0 1
      rw [hag y (ball_subset_closedBall hy)]
      exact mem_image_of_mem b (g y).property
    · rintro z ⟨hzW, hzB⟩
      obtain ⟨y, hy, rfl⟩ := hT ⟨hzW.2, hzB⟩
      refine ⟨hzW, ?_⟩
      change b (g y) ∈ a '' sphere 0 1
      rw [← hag y (ball_subset_closedBall hy)]
      exact mem_image_of_mem a (f y).property
  · rintro z ⟨hzW, hzA⟩
    exact hV ⟨hzW.1, hzA⟩
theorem qtL
    (a : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (v : S2) {W : Set E3} (hWo : IsOpen W) (hvW : a v ∈ W) :
    ∃ V : Set E3, IsOpen V ∧ a v ∈ V ∧ V ⊆ W ∧
      IsPreconnected (V ∩ (a '' closedBall (0 : E3) 1)ᶜ) := by
  let hv : ‖(v : E3)‖ = 1 := norm_eq_of_mem_sphere v
  let q : Hemisphere.Plane (v : E3) × Real → E3 :=
    fun z => a ((fri hv).symm z)
  have hqc : Qj q := a.continuous.comp
    (continuous_subtype_val.comp (fri hv).symm.continuous)
  have hqo : IsOpenMap q := a.toHomeomorph.isOpenMap.comp
    ((ee4 (v : E3)).isOpen.isOpenMap_subtype_val.comp
      (fri hv).symm.toHomeomorph.isOpenMap)
  have ajO : q 0 = a v := by
    simp [q, zHS, Hemisphere.toSphere, hv]
  have gOt (z : Hemisphere.Plane (v : E3) × Real) :
      q z ∈ (a '' closedBall (0 : E3) 1)ᶜ ↔ 0 < z.2 := by
    constructor
    · intro hz
      by_contra h
      apply hz
      refine ⟨((fri hv).symm z : E3), ?_, rfl⟩
      simpa only [mem_closedBall, dist_zero_right, qtF] using
        Real.exp_le_one_iff.mpr (le_of_not_gt h)
    · intro hz hmem
      obtain ⟨y, hy, heq⟩ := hmem
      have hyq : y = ((fri hv).symm z : E3) := a.injective heq
      subst y
      have hn : Real.exp z.2 ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right, qtF] using hy
      exact (not_le_of_gt hz) (Real.exp_le_one_iff.mp hn)
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp (hWo.preimage hqc) 0
    (show q 0 ∈ W from ajO ▸ hvW)
  refine ⟨q '' ball 0 r, hqo _ isOpen_ball, ?_, ?_, ?_⟩
  · rw [← ajO]
    exact mem_image_of_mem q (mem_ball_self hr)
  · rintro y ⟨z, hz, rfl⟩
    exact hrW hz
  · have heq : (q '' ball 0 r) ∩ (a '' closedBall (0 : E3) 1)ᶜ =
        q '' (ball 0 r ∩ {z | 0 < z.2}) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hze⟩
        exact ⟨z, ⟨hz, (gOt z).mp hze⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hze⟩, rfl⟩
        exact ⟨mem_image_of_mem q hz, (gOt z).mpr hze⟩
    rw [heq]
    have kF : Convex Real {z : Hemisphere.Plane (v : E3) × Real | 0 < z.2} :=
      (convex_Ioi (0 : Real)).linear_preimage (LinearMap.snd Real _ _)
    exact ((convex_ball (0 : Hemisphere.Plane (v : E3) × Real) r).inter kF).isPreconnected.image
      q hqc.continuousOn
theorem zH4
    (a b : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (f g : E2 → S2) {x : E2} (hx : x ∈ ball 0 1)
    (hfl : Qh (𝓡 2) (𝓡 2) ∞ f x)
    (hgl : Qh (𝓡 2) (𝓡 2) ∞ g x)
    (hag : ∀ y ∈ closedBall (0 : E2) 1, a (f y) = b (g y))
    (nZ : (a '' closedBall 0 1) ∩ (b '' closedBall 0 1) =
      (fun y => a (f y)) '' closedBall (0 : E2) 1) :
    ∃ W : Set E3, IsOpen W ∧ a (f x) ∈ W ∧
      W ∩ (a '' closedBall 0 1) = W ∩ (b '' ball 0 1)ᶜ := by
  obtain ⟨W, hWo, hpW, fq, _⟩ :=
    qtK a b f g hx hfl hgl hag
  obtain ⟨V, hVo, hpV, hVW, hconn⟩ := qtL b (g x)
    hWo (hag x (ball_subset_closedBall hx) ▸ hpW)
  have dmU : a (f x) ∈ V := hag x (ball_subset_closedBall hx) ▸ hpV
  have mtn : a '' ball (0 : E3) 1 ⊆ (b '' closedBall 0 1)ᶜ := by
    rintro z ⟨u, hu, rfl⟩ hzb
    have hzD : a u ∈ (fun y => a (f y)) '' closedBall (0 : E2) 1 :=
      nZ ▸ (show a u ∈ (a '' closedBall 0 1) ∩ (b '' closedBall 0 1) from
        ⟨mem_image_of_mem a (ball_subset_closedBall hu), hzb⟩)
    obtain ⟨y, _, hfy⟩ := hzD
    have hfu : (f y : E3) = u := a.injective hfy
    have huS : u ∈ sphere (0 : E3) 1 := hfu ▸ (f y).property
    exact (ne_of_lt (mem_ball_zero_iff.mp hu)) (mem_sphere_zero_iff_norm.mp huS)
  have zH5 : a '' closedBall (0 : E3) 1 ⊆ (b '' ball 0 1)ᶜ := by
    intro z hza hzb
    obtain ⟨u, hu, rfl⟩ := hzb
    have hzD : b u ∈ (fun y => a (f y)) '' closedBall (0 : E2) 1 :=
      nZ ▸ (show b u ∈ (a '' closedBall 0 1) ∩ (b '' closedBall 0 1) from
        ⟨hza, mem_image_of_mem b (ball_subset_closedBall hu)⟩)
    obtain ⟨y, hy, hfy⟩ := hzD
    change a (f y) = b u at hfy
    rw [hag y hy] at hfy
    have hgu : (g y : E3) = u := b.injective hfy
    have huS : u ∈ sphere (0 : E3) 1 := hgu ▸ (g y).property
    exact (ne_of_lt (mem_ball_zero_iff.mp hu)) (mem_sphere_zero_iff_norm.mp huS)
  have kO : Disjoint (V ∩ (b '' closedBall (0 : E3) 1)ᶜ)
      (frontier (a '' ball (0 : E3) 1)) := by
    apply disjoint_left.mpr
    intro z hz hza
    change z ∈ frontier (a.toHomeomorph '' ball (0 : E3) 1) at hza
    rw [← a.toHomeomorph.image_frontier, frontier_ball (0 : E3) one_ne_zero] at hza
    have hzb : z ∈ b '' sphere (0 : E3) 1 :=
      (fq ▸ (show z ∈ W ∩ (a '' sphere 0 1) from ⟨hVW hz.1, hza⟩)).2
    exact hz.2 ((image_mono sphere_subset_closedBall) hzb)
  have hcl : closure (a '' ball (0 : E3) 1) = a '' closedBall 0 1 := by
    change closure (a.toHomeomorph '' ball (0 : E3) 1) = _
    rw [← a.toHomeomorph.image_closure, closure_ball (0 : E3) one_ne_zero]
    rfl
  have a4g : a (f x) ∈ closure (a '' ball (0 : E3) 1) := by
    rw [hcl]
    exact mem_image_of_mem a (sphere_subset_closedBall (f x).property)
  obtain ⟨z, hzV, hza⟩ := mem_closure_iff.mp a4g V hVo dmU
  have hcap : V ∩ (b '' closedBall (0 : E3) 1)ᶜ ⊆ a '' ball 0 1 :=
    Poincare.Topology.c3I
      (a.toHomeomorph.isOpenMap _ isOpen_ball) hconn kO
      ⟨z, ⟨hzV, mtn hza⟩, hza⟩
  have zH6 : closure (b '' closedBall (0 : E3) 1)ᶜ = (b '' ball 0 1)ᶜ := by
    rw [closure_compl]
    change (interior (b.toHomeomorph '' closedBall (0 : E3) 1))ᶜ = _
    rw [← b.toHomeomorph.image_interior, interior_closedBall (0 : E3) one_ne_zero]
    rfl
  refine ⟨V, hVo, dmU, Subset.antisymm ?_ ?_⟩
  · intro z hz
    exact ⟨hz.1, zH5 hz.2⟩
  · intro z hz
    refine ⟨hz.1, ?_⟩
    have hzb : z ∈ V ∩ closure (b '' closedBall (0 : E3) 1)ᶜ := by
      rw [zH6]
      exact hz
    have hza := closure_mono hcap (hVo.inter_closure hzb)
    rwa [hcl] at hza
end Poincare.Manifold.kG.Rounding.iIE
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding.Normalization
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem mtk
    (b : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → S2)
    (hgi : InjOn g (closedBall 0 1))
    (hgl : ∀ x ∈ closedBall (0 : E2) 1,
      Qh (𝓡 2) (𝓡 2) ∞ g x) :
    ∃ J : E2 ≃ₗᵢ[Real] Hemisphere.Plane (g 0 : E3),
      ∃ H : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
        H '' (b '' closedBall 0 1) = closedBall 0 1 ∧
        H '' (b '' ball 0 1) = ball 0 1 ∧
        H '' (b '' sphere 0 1) = sphere 0 1 ∧
        (∀ x ∈ closedBall (0 : E2) 1,
          H (b (g x)) = (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) (J x) : E3)) ∧
        H '' ((fun x => b (g x)) '' closedBall (0 : E2) 1) =
          (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E3)) ''
            closedBall (0 : Hemisphere.Plane (g 0 : E3)) 1 ∧
        H '' ((fun x => b (g x)) '' ball (0 : E2) 1) =
          (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E3)) ''
            ball (0 : Hemisphere.Plane (g 0 : E3)) 1 ∧
        H '' ((fun x => b (g x)) '' sphere (0 : E2) 1) =
          (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E3)) ''
            sphere (0 : Hemisphere.Plane (g 0 : E3)) 1 := by
  obtain ⟨J, N, bJy, mqm⟩ :=
    qtC zero_lt_one g hgi hgl
  let H := b.symm.trans N
  have hHb (x : E3) : H (b x) = N x := by
    change N (b.symm (b x)) = N x
    rw [b.symm_apply_apply]
  have de1 : H '' (b '' closedBall (0 : E3) 1) = closedBall 0 1 := by
    rw [image_image]
    calc
      (fun x => H (b x)) '' closedBall (0 : E3) 1 = N '' closedBall 0 1 :=
        image_congr (fun x _ => hHb x)
      _ = closedBall 0 1 := bJy
  have mqn : H '' (b '' ball (0 : E3) 1) = ball 0 1 := by
    have h := congrArg interior de1
    change interior (H.toHomeomorph '' (b.toHomeomorph '' closedBall (0 : E3) 1)) =
      interior (closedBall (0 : E3) 1) at h
    rw [← H.toHomeomorph.image_interior, ← b.toHomeomorph.image_interior,
      interior_closedBall (0 : E3) one_ne_zero] at h
    exact h
  have eYd : H '' (b '' sphere (0 : E3) 1) = sphere 0 1 := by
    have h := congrArg frontier de1
    change frontier (H.toHomeomorph '' (b.toHomeomorph '' closedBall (0 : E3) 1)) =
      frontier (closedBall (0 : E3) 1) at h
    rw [← H.toHomeomorph.image_frontier, ← b.toHomeomorph.image_frontier,
      frontier_closedBall (0 : E3) one_ne_zero] at h
    exact h
  have iHk (x : E2) (hx : x ∈ closedBall 0 1) :
      H (b (g x)) = (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) (J x) : E3) := by
    rw [hHb]
    exact mqm x hx
  have himage (s : Set E2) (hs : s ⊆ closedBall 0 1) :
      H '' ((fun x => b (g x)) '' s) =
        (fun y => (Hemisphere.toSphere (norm_eq_of_mem_sphere (g 0)) y : E3)) '' (J '' s) := by
    rw [image_image, image_image]
    exact image_congr (fun x hx => iHk x (hs hx))
  refine ⟨J, H, de1, mqn, eYd, iHk, ?_, ?_, ?_⟩
  · rw [himage _ Subset.rfl, J.image_closedBall]
    simp only [map_zero]
  · rw [himage _ ball_subset_closedBall, J.image_ball]
    simp only [map_zero]
  · rw [himage _ sphere_subset_closedBall, J.image_sphere]
    simp only [map_zero]
end Poincare.Manifold.kG.Rounding.Normalization
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qf Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zRE
    (γ : S1 → E2)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ)
    (A B : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : A '' sphere (0 : E2) 1 = range γ)
    (hB : B '' sphere (0 : E2) 1 = range γ)
    {a b : Real} (hab : a < b) :
    ∃ q : Qg (𝓡 1) (𝓡 1) S1 S1 ∞,
      (∀ p : S1, B (q p) = A p) ∧
      ∃ ε : Real, 0 < ε ∧ ε < 1 ∧
        ∃ Q : Qg (𝓡 2) (𝓡 2) E2 E2 ∞,
          ∃ G : Qg 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
              (Real × E2) (Real × E2) ∞,
            (∀ z, (G z).1 = z.1) ∧
            (∀ t x, t ≤ a → G (t, x) = (t, x)) ∧
            (∀ (t : Real) (p : S1), G (t, γ p) = (t, γ p)) ∧
            (∀ t x, b ≤ t → G (t, x) = (t, Q x)) ∧
            ∀ (p : S1) (ρ : Real), |ρ - 1| < ε →
              Q (B (ρ • (q p : E2))) = A (ρ • (p : E2)) := by
  obtain ⟨q, hq, ε, hε, hε1, K, hK, G₀, j8m, zRF, afvP,
    zRG, zRH⟩ :=
    zRI γ hγ A B hA hB hab
  have zRJ (z : Real × E2) : (G₀.symm z).1 = z.1 := by
    rw [← j8m (G₀.symm z), G₀.apply_symm_apply]
  let Φ (t : Real) : Qg (𝓡 2) (𝓡 2) E2 E2 ∞ := {
    toEquiv := {
      toFun := fun x => (G₀ (t, x)).2
      invFun := fun x => (G₀.symm (t, x)).2
      left_inv := fun x => by
        change (G₀.symm (t, (G₀ (t, x)).2)).2 = x
        have he : (t, (G₀ (t, x)).2) = G₀ (t, x) :=
          Prod.ext (j8m (t, x)).symm rfl
        rw [he, G₀.symm_apply_apply]
      right_inv := fun x => by
        change (G₀ (t, (G₀.symm (t, x)).2)).2 = x
        have he : (t, (G₀.symm (t, x)).2) = G₀.symm (t, x) :=
          Prod.ext (zRJ (t, x)).symm rfl
        rw [he, G₀.apply_symm_apply] }
    contMDiff_toFun := (contDiff_snd.comp
      (G₀.contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id))).contMDiff
    contMDiff_invFun := (contDiff_snd.comp
      (G₀.symm.contMDiff.contDiff.comp (contDiff_const.prodMk contDiff_id))).contMDiff }
  let θ : Real → Real := fun t => a + (b - a) * Real.smoothTransition ((t - a) / (b - a))
  have hθ : ContDiff Real ∞ θ := contDiff_const.add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))
  have hθa (t : Real) (ht : t ≤ a) : θ t = a := by
    have h := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)
    simp [θ, h]
  have hθb (t : Real) (ht : b ≤ t) : θ t = b := by
    have h : Real.smoothTransition ((t - a) / (b - a)) = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
    simp [θ, h]
  let G : Qg 𝓘(Real, Real × E2) 𝓘(Real, Real × E2)
      (Real × E2) (Real × E2) ∞ := {
    toEquiv := {
      toFun := fun z => (z.1, Φ (θ z.1) z.2)
      invFun := fun z => (z.1, (Φ (θ z.1)).symm z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
    contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.comp
      (G₀.contMDiff.contDiff.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)))).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.comp
      (G₀.symm.contMDiff.contDiff.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd)))).contMDiff }
  refine ⟨q, hq, ε, hε, hε1, Φ b, G, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro t x ht
    change (t, (G₀ (θ t, x)).2) = (t, x)
    rw [hθa t ht, zRF a x le_rfl]
  · intro t p
    change (t, (G₀ (θ t, γ p)).2) = (t, γ p)
    rw [zRG]
  · intro t x ht
    change (t, Φ (θ t) x) = (t, Φ b x)
    rw [hθb t ht]
  · intro p ρ hρ
    exact congrArg Prod.snd (zRH b p ρ le_rfl hρ)
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
local notation "IR2" => 𝓘(Real, Real × Real)
theorem zMg
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (a b : Fin 2 → Real) (F : Fin 2 → Qb (Real × Real) S2)
    {w c r R : Real} (hw : 0 < w) (hr : 0 < r) (hrw : r < w) (hrR : r < R)
    (hsource : ∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w)
    (hF : ∀ i, Qi IR2 (𝓡 2) ∞ (F i) (F i).source)
    (hFi : ∀ i, Qi (𝓡 2) IR2 ∞ (F i).symm (F i).target)
    (ju : ∀ i z, z ∈ (F i).source → inner Real v (g (F i z)) = c + z.2)
    (U : Fin 2 → Set (Real ∙ v)ᗮ) (hU : ∀ i, IsOpen (U i))
    (eAo : Pairwise (fun i j => Disjoint (U i) (U j)))
    (kO : ∀ i, (Real ∙ v)ᗮ.orthogonalProjectionOnto (g p) ∉ U i)
    (aAt : ∀ i q, q ∈ (F i).target →
      (Real ∙ v)ᗮ.orthogonalProjectionOnto (g q) ∈ U i) :
    ∃ K : Set E3, Ql K ∧
      K ⊆ {x | |inner Real v x - c| ≤ R ∧
        (Real ∙ v)ᗮ.orthogonalProjectionOnto x ∈ U 0 ∪ U 1} ∧
      ∃ D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ x, inner Real v (D x) = inner Real v x) ∧
        (∀ x, inner Real v x = c → D x = x) ∧
        (∀ x ∉ K, D x = x) ∧
        (∀ i t, t ∈ Icc (-r) r → ∀ s ∈ Icc (a i) (b i),
          D (g (F i (s, t))) = g (F i (s, 0)) + t • v) ∧
        ∃ V : Set E3, IsOpen V ∧ g p ∈ V ∧ EqOn D id V := by
  choose K hK hKU D hDh asP aUU eAp using fun i : Fin 2 =>
    zMh hg hv (F i) hw hr hrw hrR
      (hsource i) (hF i) (hFi i) (ju i) (hU i) (aAt i)
  let O : Fin 2 → Set E3 := fun i =>
    (fun x => (Real ∙ v)ᗮ.orthogonalProjectionOnto x) ⁻¹' U i
  have hKO (i : Fin 2) : K i ⊆ O i := fun x hx => (hKU i hx).2
  have zMi : Pairwise (fun i j => Disjoint (O i) (O j)) := by
    intro i j hij
    exact (eAo hij).preimage _
  obtain ⟨hcompact, _, hfix, hagree⟩ :=
    Diffeomorph.zMj D K O hK hKO zMi aUU
  let A := (D 0).trans (D 1)
  have aSL : g p ∉ K 0 ∪ K 1 := by
    rintro (h0 | h1)
    · exact kO 0 (hKO 0 h0)
    · exact kO 1 (hKO 1 h1)
  refine ⟨K 0 ∪ K 1, hcompact, ?_, A, ?_, ?_, hfix, ?_,
    (K 0 ∪ K 1)ᶜ, hcompact.isClosed.isOpen_compl, aSL,
    fun x hx => hfix x hx⟩
  · intro x hx
    rcases hx with h0 | h1
    · exact ⟨(hKU 0 h0).1, Or.inl (hKU 0 h0).2⟩
    · exact ⟨(hKU 1 h1).1, Or.inr (hKU 1 h1).2⟩
  · intro x
    exact (D 0).zMk (D 1) (fun x => inner Real v x) (hDh 0) (hDh 1) x
  · intro x hx
    change D 1 (D 0 x) = x
    rw [asP 0 x hx, asP 1 x hx]
  · intro i t ht s hs
    have hst : (s, t) ∈ (F i).source := by
      rw [hsource i]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
        ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hmem : g (F i (s, t)) ∈ O i :=
      aAt i (F i (s, t)) ((F i).map_source hst)
    exact (hagree i hmem).trans (eAp i t ht s hs)
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2+1) := ⟨by simp⟩
theorem zDu
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0)
    (e : Qb E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qi (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qi (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) - (x 0)^2 + (x 1)^2)
    {ε : Real} (hε : 0 < ε) :
    ∃ s : Real, 0 < s ∧ s < ε ∧ 3*s/2 < ε ∧
      ∃ d : Qb E2 S2,
        0 ∈ d.source ∧ d 0 = bGI ∧
        Qi (𝓡 2) (𝓡 2) ∞ d d.source ∧
        Qi (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
        ∃ r > 0, closedBall (0 : E2) r ⊆ d.source ∧
          (∀ x ∈ closedBall (0 : E2) r, Real.sqrt s • x ∈ e.source) ∧
          ∃ T F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
            (∀ y : E3, F y = T (shear y)) ∧
            (∀ y : E3, inner Real v (T y) = inner Real v (f p)+s*(y 2+1)) ∧
            F '' closedBall (0 : E3) 1 = T '' {y | polynomial y ≤ 1} ∧
            F '' ball (0 : E3) 1 = T '' {y | polynomial y < 1} ∧
            F '' sphere (0 : E3) 1 =
              (T '' rE) ∪ ((T ∘ b2M 1) '' closedBall (0 : E2) (Real.sqrt (1/8))) ∪
                ((T ∘ b2M (-1)) '' closedBall (0 : E2) (Real.sqrt (1/8))) ∪
                ((T ∘ bYk) '' closedBall (0 : E2) (Real.sqrt (3/4))) ∧
            (∀ q : S2, inner Real v (F q) = inner Real v (f p)+s*(height q+1)) ∧
            ∀ x ∈ closedBall (0 : E2) r, F (d x) = f (e (Real.sqrt s • x)) := by
  let s := ε/4
  have hs : 0 < s := by dsimp [s]; positivity
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hfσ : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) + ∑ i : Fin 2, (![-1, 1] i : Real) * (x i)^2 := by
    intro x hx
    rw [zF x hx]
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨J, a, ha, has, _, D, axY, _, hD⟩ :=
    gN4
      hf hv p hp e he0 hep he hei ![-1, 1] hfσ
  have mrC (x : E2) (hx : x ∈ closedBall (0 : E2) a) :
      D (f (e x)) = (J x : E3) + (inner Real v (f p)-(x 0)^2+(x 1)^2) • v := by
    rw [hD x hx]
    congr 2
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨d, hd0, hdp, hd, hdi, J₀, b, hb, hbs, _, D₀, hD₀, _, _, amm⟩ :=
    zJP
  obtain ⟨H, bqD, hH⟩ := qrH hv (inner Real v (f p)) hs J₀ J
  let T := (D₀.trans H).trans D.symm
  let F := shear.trans T
  have hT (y : E3) : T y = D.symm (H (D₀ y)) := rfl
  have hF (y : E3) : F y = T (shear y) := rfl
  have hDi (y : E3) : inner Real v (D.symm y) = inner Real v y := by
    simpa only [D.apply_symm_apply] using (axY (D.symm y)).symm
  have cvP (y : E3) : inner Real v (T y) = inner Real v (f p)+s*(y 2+1) := by
    rw [hT, hDi, bqD, hD₀]
  let r := min b (a/Real.sqrt s)
  have hr : 0 < r := lt_min hb (div_pos ha hroot)
  have hrb : closedBall (0 : E2) r ⊆ closedBall (0 : E2) b :=
    closedBall_subset_closedBall (min_le_left _ _)
  have jg (x : E2) (hx : x ∈ closedBall (0 : E2) r) :
      Real.sqrt s • x ∈ closedBall (0 : E2) a := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hroot]
    have hx' := mem_closedBall_zero_iff.mp hx
    have hra : Real.sqrt s*r ≤ a := by
      have := (le_div_iff₀ hroot).mp (min_le_right b (a/Real.sqrt s))
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hx' hroot.le) hra
  have himage (K : Set E3) : F '' K = T '' (shear '' K) := image_comp T shear K
  refine ⟨s, hs, by dsimp [s]; linarith, by dsimp [s]; linarith,
    d, hd0, hdp, hd, hdi, r, hr, fun x hx => hbs (hrb hx),
    fun x hx => has (jg x hx), T, F, hF, cvP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [himage, mrG]
  · rw [himage, mrH]
  · rw [himage, zJQ,
      image_union, image_union, image_union, image_comp, image_comp, image_comp]
  · intro q
    exact cvP (shear q)
  · intro x hx
    rw [hF, hT, amm x (hrb hx), hH]
    have halg : inner Real v (f p)+s*((-1-(x 0)^2+(x 1)^2)+1) =
        inner Real v (f p)-((Real.sqrt s • x) 0)^2+((Real.sqrt s • x) 1)^2 := by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hs.le]
      ring
    rw [halg, ← mrC (Real.sqrt s • x) (jg x hx), D.symm_apply_apply]
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Riemannian.akh
private abbrev S2 := sphere (0 : Qf Real (Fin 3)) 1
private instance : Fact (Module.finrank Real (Qf Real (Fin (1 + 1))) = 1 + 1) :=
  ⟨by simp⟩
theorem f2X
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {a b : Real} (hab : a ≤ b)
    (l7 : ∀ p : S2, h p ∈ Icc a b ->
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0) :
    let D := (ady 2).abj
    ∃ U : Opens S2,
      (U : Set S2) = {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}ᶜ ∧
      {p : S2 | p ∈ U ∧ h p ∈ Icc a b} = h ⁻¹' Icc a b ∧
      IsCompact {p : S2 | p ∈ U ∧ h p ∈ Icc a b} ∧
      (∀ c ∈ Icc a b, (U : Set S2) ∩ h ⁻¹' {c} = h ⁻¹' {c}) ∧
      ∃ hreg : ∀ p ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0,
      ∃ (V : Set S2) (δ : Real) (Φ : Real × S2 -> S2),
        IsOpen V ∧ {p : S2 | p ∈ U ∧ h p = a} ⊆ V ∧ V ⊆ U ∧ 0 < δ ∧
        ContMDiffOn (𝓘(Real, Real).prod (𝓡 2)) (𝓡 2) ∞ Φ
          (Ioo (-δ) (b - a + δ) ×ˢ V) ∧
        (∀ p ∈ V, Φ (0, p) = p) ∧
        (∀ p ∈ V, (∀ t ∈ Ioo (-δ) (b - a + δ), Φ (t, p) ∈ U) ∧
          IsMIntegralCurveOn (I := 𝓡 2) (fun t => Φ (t, p))
            (D.aBx h) (Ioo (-δ) (b - a + δ))) ∧
        ∀ c ∈ Icc a b,
          letI := ahu hh U hreg 1 a
          letI := ahu hh U hreg 1 c
          ∃ e : Diffeomorph (𝓡 1) (𝓡 1) (akZ h U a) (akZ h U c) ∞,
            ∀ x, aai h U c (e x) = Φ (c - a, aai h U a x) := by
  let U : Opens S2 :=
    ⟨{p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0}ᶜ,
      (Poincare.Geometry.Manifold.jec
        (hh.of_le (by simp))).isOpen_compl⟩
  have hreg : ∀ p ∈ U, mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0 := fun _ hp => hp
  have sW : {p : S2 | p ∈ U ∧ h p ∈ Icc a b} = h ⁻¹' Icc a b := by
    ext p
    constructor
    · exact fun hp => hp.2
    · exact fun hp => ⟨l7 p hp, hp⟩
  have hcompact : IsCompact {p : S2 | p ∈ U ∧ h p ∈ Icc a b} := by
    rw [sW]
    exact (isClosed_Icc.preimage hh.continuous).isCompact
  refine ⟨U, rfl, sW, hcompact, ?_, hreg, ?_⟩
  · intro c hc
    apply inter_eq_right.mpr
    intro p hp
    exact l7 p (show h p ∈ Icc a b by
      have heq : h p = c := hp
      rw [heq]
      exact hc)
  · exact (ady 2).abj.nSt
      hh U hreg hab hcompact
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qf Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
theorem zwd
    (P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) (p : S1)
    (hp : (p : E2) ∈ P.source)
    (fq : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → P x ∈ sphere (0 : E2) 1) :
    inner Real (P p) (fderiv Real P p p) ≠ 0 := by
  obtain ⟨f, hf, heq⟩ := qoD P p hp fq
  change (Subtype.val ∘ f) =ᶠ[𝓝 p] (P ∘ Subtype.val) at heq
  have hfp : (f p : E2) = P p := heq.eq_of_nhds
  let L := mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) p
  let J := mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) (f p)
  let B := mfderiv (𝓡 1) (𝓡 1) f p
  have hP : Qh (𝓡 2) (𝓡 2) ∞ P (p : E2) :=
    ⟨P, hp, eqOn_refl _ _⟩
  have hPi : Injective (fderiv Real P p) := by
    rw [← mfderiv_eq_fderiv]
    exact (hP.mfderivToContinuousLinearEquiv (by simp)).injective
  have hBs : Surjective B := (hf.mfderivToContinuousLinearEquiv (by simp)).surjective
  have mpo := mfderiv_comp p
    ((contMDiff_coe_sphere (n := 1) (m := ∞) (f p)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have mpp := mfderiv_comp p (hP.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (n := 1) (m := ∞) p).mdifferentiableAt (by simp))
  have aap := heq.mfderiv_eq (I := 𝓡 1) (I' := 𝓡 2)
  rw [mpo, mpp, mfderiv_eq_fderiv] at aap
  intro hz
  have fai : J.range = (Real ∙ (f p : E2))ᗮ := by
    convert! range_mvfderiv_subtypeVal (f p)
  have hmem : fderiv Real P p p ∈ J.range := by
    rw [fai, Submodule.mem_orthogonal_singleton_iff_inner_right, hfp]
    exact hz
  obtain ⟨y, hy⟩ := hmem
  obtain ⟨x, hxy⟩ := hBs y
  have hDp : fderiv Real P p (L x) = fderiv Real P p p := by
    have hh := congrArg (fun A => A x) aap
    change J (B x) = fderiv Real P p (L x) at hh
    exact hh.symm.trans ((congrArg J hxy).trans hy)
  have hLx : L x = (p : E2) := hPi hDp
  have j5s : L.range = (Real ∙ (p : E2))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have zwe : (p : E2) ∈ (Real ∙ (p : E2))ᗮ := by
    rw [← j5s]
    exact ⟨x, hLx⟩
  have hpp := Submodule.mem_orthogonal_singleton_iff_inner_right.mp zwe
  simp at hpp
theorem zv0
    (P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) (p : S1)
    (hp : (p : E2) ∈ P.source)
    (fq : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 → P x ∈ sphere (0 : E2) 1)
    (abY : ∀ᶠ t in 𝓝[>] (0 : Real), 1 < ‖P ((1 + t) • (p : E2))‖) :
    ∀ᶠ t in 𝓝[<] (0 : Real), ‖P ((1 + t) • (p : E2))‖ < 1 := by
  have d7A : ‖P p‖ = 1 := mem_sphere_zero_iff_norm.mp
    ((Filter.Eventually.self_of_nhds fq) p.property)
  have hdP := (P.contMDiffOn.contMDiffAt (P.open_source.mem_nhds hp)).contDiffAt.differentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have aak : HasDerivAt (fun t : Real => P ((1 + t) • (p : E2)))
      (fderiv Real P p p) 0 := by
    have hd := ((hasDerivAt_const (0 : Real) (1 : Real)).add (hasDerivAt_id 0)).smul_const (p : E2)
    have hP0 : HasFDerivAt P (fderiv Real P p) ((1 + (0 : Real)) • (p : E2)) := by
      simpa using hdP.hasFDerivAt
    convert! hP0.comp_hasDerivAt 0
      (show HasDerivAt (fun t : Real => (1 + t) • (p : E2)) (p : E2) 0 by simpa using hd)
  have hright := aak.norm_sq.tendsto_slope_zero_right
  have hleft := aak.norm_sq.tendsto_slope_zero_left
  simp only [zero_add, add_zero, one_smul, d7A, one_pow] at hright hleft
  have hnonneg : 0 ≤ 2 * inner Real (P p) (fderiv Real P p p) := by
    apply ge_of_tendsto hright
    filter_upwards [abY, self_mem_nhdsWithin] with t ht htpos
    change 0 ≤ t⁻¹ * (‖P ((1 + t) • (p : E2))‖ ^ 2 - 1)
    exact mul_nonneg (inv_nonneg.mpr htpos.le) (by nlinarith)
  have hnormal := zwd P p hp fq
  have hpos : 0 < 2 * inner Real (P p) (fderiv Real P p p) := by
    have : 0 < inner Real (P p) (fderiv Real P p p) :=
      lt_of_le_of_ne (by linarith) hnormal.symm
    positivity
  have eI5 := hleft.eventually (lt_mem_nhds hpos)
  filter_upwards [eI5, self_mem_nhdsWithin] with t ht aOw
  change 0 < t⁻¹ * (‖P ((1 + t) • (p : E2))‖ ^ 2 - 1) at ht
  have dz0 : ‖P ((1 + t) • (p : E2))‖ ^ 2 - 1 < 0 :=
    (mul_pos_iff.mp ht).resolve_left (fun hh => (not_lt_of_ge (inv_nonpos.mpr aOw.le)) hh.1) |>.2
  nlinarith [norm_nonneg (P ((1 + t) • (p : E2)))]
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E1 := Qf Real (Fin 1)
private abbrev E2 := Qf Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private theorem zD7
    (v w : E2) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (Jv : E1 ≃ₗᵢ[Real] Hemisphere.Plane v)
    (Jw : E1 ≃ₗᵢ[Real] Hemisphere.Plane w) :
    ∃ H : Qg (𝓡 2) (𝓡 2) E2 E2 ∞,
      H '' closedBall 0 1 = closedBall 0 1 ∧
      ∀ x : E1, H (Hemisphere.toSphere hv (Jv x)) =
        (Hemisphere.toSphere hw (Jw x) : E2) := by
  let R : E2 ≃ₗᵢ[Real] E2 := (Real ∙ (v - w))ᗮ.reflection
  have hRv : R v = w := Submodule.reflection_sub (hv.trans hw.symm)
  have zD8 : R.symm w = v := by rw [← hRv, R.symm_apply_apply]
  have hRp (x : Hemisphere.Plane v) : R (x : E2) ∈ Hemisphere.Plane w := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← hRv, R.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  have zD9 (x : Hemisphere.Plane w) : R.symm (x : E2) ∈ Hemisphere.Plane v := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [← zD8, R.symm.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  let Rp : Hemisphere.Plane v ≃ₗᵢ[Real] Hemisphere.Plane w := {
    toFun := fun x => ⟨R x, hRp x⟩
    invFun := fun x => ⟨R.symm x, zD9 x⟩
    left_inv := fun x => Subtype.ext (R.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (R.apply_symm_apply x)
    map_add' := fun x y => Subtype.ext (R.map_add x y)
    map_smul' := fun a x => Subtype.ext (R.map_smul a x)
    norm_map' := fun x => R.norm_map x }
  let T := (Rp.symm.trans Jv.symm).trans Jw
  let L := Hemisphere.ezq w T.toContinuousLinearEquiv
  let N := by3.neighborhood L
  let P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ := {
    toPartialEquiv := N.toPartialEquiv
    open_source := N.open_source
    open_target := N.open_target
    contMDiffOn_toFun := by3.iGL L
    contMDiffOn_invFun := by3.moX L }
  have hNs : closedBall (0 : E2) 1 ⊆ N.source := by3.b2K L
  obtain ⟨F, hF⟩ := iHj zero_lt_one N
    (N.injOn.mono hNs) (fun x hx => ⟨P, hNs hx, fun _ _ => rfl⟩)
  have bpQ : F '' closedBall 0 1 = closedBall 0 1 := by
    calc
      F '' closedBall 0 1 = N '' closedBall 0 1 := image_congr (fun x hx => hF x hx)
      _ = closedBall 0 1 := by3.image_closedBall L
  have ivu (z : Hemisphere.Plane v) :
      R (Hemisphere.toSphere hv z : E2) = (Hemisphere.toSphere hw (Rp z) : E2) := by
    have he : ((Rp z : Hemisphere.Plane w) : E2) + w = R ((z : E2) + v) := by
      rw [R.map_add, hRv]
      rfl
    change R (‖(z : E2) + v‖⁻¹ • ((z : E2) + v)) =
      ‖((Rp z : Hemisphere.Plane w) : E2) + w‖⁻¹ •
        (((Rp z : Hemisphere.Plane w) : E2) + w)
    rw [he, R.norm_map, R.map_smul]
  let H := R.toContinuousLinearEquiv.toDiffeomorph.trans F
  refine ⟨H, ?_, ?_⟩
  · change (F ∘ R) '' closedBall 0 1 = closedBall 0 1
    rw [image_comp, R.image_closedBall]
    simpa only [map_zero] using bpQ
  · intro x
    change F (R (Hemisphere.toSphere hv (Jv x) : E2)) = _
    rw [ivu, hF _ (sphere_subset_closedBall
      (Hemisphere.toSphere hw (Rp (Jv x))).property)]
    rw [by3.iGM L (Hemisphere.toSphere hw (Rp (Jv x))).property]
    change ‖L (Hemisphere.chart hw (Rp (Jv x)) : E2)‖⁻¹ •
      L (Hemisphere.chart hw (Rp (Jv x)) : E2) = _
    rw [Hemisphere.j49 hw L T.toContinuousLinearEquiv
      (Hemisphere.j5a T.toContinuousLinearEquiv)
      (Hemisphere.j5b T.toContinuousLinearEquiv)]
    change (Hemisphere.toSphere hw (Jw (Jv.symm (Rp.symm (Rp (Jv x))))) : E2) = _
    rw [Rp.symm_apply_apply, Jv.symm_apply_apply]
theorem zEa
    (A B : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    {r : Real} (hr : 0 < r)
    (f g : E1 → S1)
    (hfi : InjOn f (closedBall 0 r))
    (hfl : ∀ x ∈ closedBall (0 : E1) r,
      Qh (𝓡 1) (𝓡 1) ∞ f x)
    (hgi : InjOn g (closedBall 0 r))
    (hgl : ∀ x ∈ closedBall (0 : E1) r,
      Qh (𝓡 1) (𝓡 1) ∞ g x) :
    ∃ Q : Qg (𝓡 2) (𝓡 2) E2 E2 ∞,
      Q '' (A '' closedBall 0 1) = B '' closedBall 0 1 ∧
      ∀ x ∈ closedBall (0 : E1) r, Q (A (f x)) = B (g x) := by
  obtain ⟨Jf, F, bpQ, hF⟩ :=
    Compression.mql hr f hfi hfl
  obtain ⟨Jg, G, cvO, hG⟩ :=
    Compression.mql hr g hgi hgl
  obtain ⟨H, de1, hH⟩ := zD7 (f 0) (g 0)
    (norm_eq_of_mem_sphere (f 0)) (norm_eq_of_mem_sphere (g 0)) Jf Jg
  let Q := A.symm.trans (F.trans (H.trans (G.symm.trans B)))
  have bK2 : G.symm '' closedBall 0 1 = closedBall 0 1 := by
    calc
      G.symm '' closedBall 0 1 = G.symm '' (G '' closedBall 0 1) :=
        congrArg (image G.symm) cvO.symm
      _ = closedBall 0 1 := G.toEquiv.symm_image_image _
  have hAsymm : A.symm '' (A '' closedBall 0 1) = closedBall 0 1 :=
    A.toEquiv.symm_image_image _
  refine ⟨Q, ?_, ?_⟩
  · change (B ∘ G.symm ∘ H ∘ F ∘ A.symm) '' (A '' closedBall 0 1) = _
    rw [image_comp, image_comp, image_comp, image_comp,
      hAsymm, bpQ, de1, bK2]
  · intro x hx
    change B (G.symm (H (F (A.symm (A (f x)))))) = B (g x)
    rw [A.symm_apply_apply, hF x hx, hH, ← hG x hx, G.symm_apply_apply]
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace
namespace Poincare.Manifold.kG.akl.Compression
open Rounding
private abbrev E2 := Qf Real (Fin 2)
variable {v : E2}
private theorem eeI : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
def a17 (hv : ‖v‖ = 1) :
    Qg 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 2)
      (Hemisphere.Plane v × Real) E2 ∞ := by
  let a := Real.sqrt 2
  have ha : a ≠ 0 := eeI.ne'
  let D : Qg 𝓘(Real, Hemisphere.Plane v × Real)
      𝓘(Real, Real × Hemisphere.Plane v)
      (Hemisphere.Plane v × Real) (Real × Hemisphere.Plane v) ∞ := {
    toFun := fun p => ((p.2 + 1) / a, a⁻¹ • p.1)
    invFun := fun p => (a • p.2, a * p.1 - 1)
    left_inv := by
      intro p
      apply Prod.ext
      · simp only [smul_smul, mul_inv_cancel₀ ha, one_smul]
      · change a * ((p.2 + 1) / a) - 1 = p.2
        field_simp
        <;> ring
    right_inv := by
      intro p
      apply Prod.ext
      · change (a * p.1 - 1 + 1) / a = p.1
        field_simp
        <;> ring
      · simp only [smul_smul, inv_mul_cancel₀ ha, one_smul]
    contMDiff_toFun := by
      change ContMDiff 𝓘(Real, Hemisphere.Plane v × Real)
        𝓘(Real, Real × Hemisphere.Plane v) ∞
        (fun p : Hemisphere.Plane v × Real => ((p.2 + 1) / a, a⁻¹ • p.1))
      apply ContDiff.contMDiff
      fun_prop
    contMDiff_invFun := by
      change ContMDiff 𝓘(Real, Real × Hemisphere.Plane v)
        𝓘(Real, Hemisphere.Plane v × Real) ∞
        (fun p : Real × Hemisphere.Plane v => (a • p.2, a * p.1 - 1))
      apply ContDiff.contMDiff
      fun_prop }
  exact D.trans (Poincare.Geometry.Euclidean.aDg hv).toDiffeomorph
@[simp] theorem mqo (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p =
      ((p.2 + 1) / Real.sqrt 2) • v + (Real.sqrt 2)⁻¹ • (p.1 : E2) := rfl
theorem f21 (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    ⟪v, a17 hv p⟫ = (p.2 + 1) / Real.sqrt 2 := by
  exact Poincare.Geometry.Euclidean.cF8 hv _
theorem f22 (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    ‖a17 hv p‖ ^ 2 = (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) / 2 := by
  have hp := Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.property
  have hs := Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)
  rw [mqo, norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one,
    inner_smul_left, inner_smul_right, hp, mul_zero, add_zero, Submodule.norm_coe]
  field_simp [eeI.ne']
  nlinarith
theorem iHl (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈ closedBall (0 : E2) 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 ≤ 2 := by
  rw [mem_closedBall, dist_zero_right]
  have h := f22 hv p
  constructor <;> intro hp <;> nlinarith [norm_nonneg (a17 hv p)]
theorem mqp (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈ ball (0 : E2) 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 < 2 := by
  rw [mem_ball, dist_zero_right]
  have h := f22 hv p
  constructor <;> intro hp <;> nlinarith [norm_nonneg (a17 hv p)]
theorem f23 (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈ sphere (0 : E2) 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 = 2 := by
  rw [mem_sphere, dist_zero_right]
  have h := f22 hv p
  constructor <;> intro hp <;> nlinarith [norm_nonneg (a17 hv p)]
def ccD (hv : ‖v‖ = 1) : TopologicalSpace.Opens E2 :=
  ⟨(a17 hv).symm ⁻¹' dr7,
    j5W.preimage (a17 hv).symm.continuous⟩
def bGG (hv : ‖v‖ = 1) :
    Qg 𝓘(Real, Hemisphere.Plane v × Real) (𝓡 2)
      (Hemisphere.Plane v × Real) (ccD hv) ∞ :=
  (cDf 1).trans
    ((a17 hv).f24 ezF (ccD hv)
      (fun p => by
        change (a17 hv).symm (a17 hv p) ∈ dr7 ↔ _
        rw [Diffeomorph.symm_apply_apply]
        rfl))
def eeJ (hv : ‖v‖ = 1) :
    Qg (𝓡 2) 𝓘(Real, Hemisphere.Plane v × Real)
      (ccD hv) (Hemisphere.Plane v × Real) ∞ :=
  (bGG hv).symm
@[simp] theorem eYq (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (bGG hv p : E2) =
      a17 hv (cDf 1 p) := rfl
theorem iHm (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (bGG hv p : E2) ∈ closedBall 0 1 ↔ p.2 ∈ Icc (0 : Real) 1 := by
  rw [eYq, iHl]
  simpa only [one_pow, one_add_one_eq_two] using qpR 1 p
theorem iHn (hv : ‖v‖ = 1)
    (p : Hemisphere.Plane v × Real) :
    (bGG hv p : E2) ∈ ball 0 1 ↔ p.2 ∈ Ioo (0 : Real) 1 := by
  rw [eYq, mqp]
  simpa only [one_pow, one_add_one_eq_two] using
    qpS 1 p
theorem mqq (hv : ‖v‖ = 1) :
    closedBall (0 : E2) 1 ∩ ccD hv =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E2)) ''
        {p | p.2 ∈ Icc (0 : Real) 1} := by
  ext y
  constructor
  · rintro ⟨hy, hyC⟩
    let z : ccD hv := ⟨y, hyC⟩
    refine ⟨eeJ hv z, ?_, ?_⟩
    · apply (iHm hv _).mp
      simpa only [eeJ, Diffeomorph.apply_symm_apply] using hy
    · exact congrArg Subtype.val ((bGG hv).apply_symm_apply z)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(iHm hv p).mpr hp,
      (bGG hv p).property⟩
theorem mqr (hv : ‖v‖ = 1) :
    ball (0 : E2) 1 ∩ ccD hv =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E2)) ''
        {p | p.2 ∈ Ioo (0 : Real) 1} := by
  ext y
  constructor
  · rintro ⟨hy, hyC⟩
    let z : ccD hv := ⟨y, hyC⟩
    refine ⟨eeJ hv z, ?_, ?_⟩
    · apply (iHn hv _).mp
      simpa only [eeJ, Diffeomorph.apply_symm_apply] using hy
    · exact congrArg Subtype.val ((bGG hv).apply_symm_apply z)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(iHn hv p).mpr hp,
      (bGG hv p).property⟩
private theorem iHo (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' ball 0 1 =
      {y | y ∈ sphere (0 : E2) 1 ∧ (Real.sqrt 2)⁻¹ < ⟪v, y⟫} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Hemisphere.toSphere hv x).property, ?_⟩
    have := (Hemisphere.gNS hv
      (show (0 : Real) ≤ 1 by norm_num) x).mpr (mem_ball_zero_iff.mp hx)
    simpa [Hemisphere.bcR, one_add_one_eq_two] using this
  · rintro ⟨hy, hh⟩
    let p : sphere (0 : E2) 1 := ⟨y, hy⟩
    have hp : p ∈ Hemisphere.toSphere hv '' ball (0 : Hemisphere.Plane v) 1 := by
      rw [Hemisphere.mqs hv (show (0 : Real) ≤ 1 by norm_num)]
      simpa [Hemisphere.bcR, p, one_add_one_eq_two] using hh
    obtain ⟨x, hx, heq⟩ := hp
    exact ⟨x, hx, congrArg Subtype.val heq⟩
private theorem iHp (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' closedBall 0 1 =
      {y | y ∈ sphere (0 : E2) 1 ∧ (Real.sqrt 2)⁻¹ ≤ ⟪v, y⟫} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Hemisphere.toSphere hv x).property, ?_⟩
    have := (Hemisphere.j5X hv
      (show (0 : Real) ≤ 1 by norm_num) x).mpr (by simpa using hx)
    simpa [Hemisphere.bcR, one_add_one_eq_two] using this
  · rintro ⟨hy, hh⟩
    let p : sphere (0 : E2) 1 := ⟨y, hy⟩
    have hp : p ∈ Hemisphere.toSphere hv '' closedBall (0 : Hemisphere.Plane v) 1 := by
      rw [Hemisphere.qpT hv (show (0 : Real) ≤ 1 by norm_num)]
      simpa [Hemisphere.bcR, p, one_add_one_eq_two] using hh
    obtain ⟨x, hx, heq⟩ := hp
    exact ⟨x, hx, congrArg Subtype.val heq⟩
private theorem mqt (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' sphere 0 1 =
      {y | y ∈ sphere (0 : E2) 1 ∧ ⟪v, y⟫ = (Real.sqrt 2)⁻¹} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(Hemisphere.toSphere hv x).property, ?_⟩
    have hxnorm : ‖x‖ = 1 := by simpa using hx
    have hn := Hemisphere.j5Y hv x
    rw [hxnorm] at hn
    have heq : ‖(x : E2) + v‖ = Real.sqrt 2 := by
      nlinarith [norm_nonneg ((x : E2) + v), eeI,
        Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)]
    rw [Hemisphere.gNC, heq]
  · rintro ⟨hy, hh⟩
    have fXr : y ∈ (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) ''
        closedBall 0 1 := by rw [iHp hv]; exact ⟨hy, hh.ge⟩
    obtain ⟨x, hx, rfl⟩ := fXr
    refine ⟨x, ?_, rfl⟩
    have hle : ‖x‖ ≤ 1 := by simpa using hx
    have hnot : ¬ ‖x‖ < 1 := by
      intro hlt
      have hi := (Hemisphere.gNS hv
        (show (0 : Real) ≤ 1 by norm_num) x).mpr hlt
      have hi' : (Real.sqrt 2)⁻¹ < ⟪v, (Hemisphere.toSphere hv x : E2)⟫ := by
        simpa [Hemisphere.bcR, one_add_one_eq_two] using hi
      linarith
    simpa using le_antisymm hle (le_of_not_gt hnot)
private theorem iHq (hv : ‖v‖ = 1) (p : Hemisphere.Plane v × Real) :
    a17 hv p ∈
        (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' ball 0 1 ↔
      ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 = 2 ∧ 0 < p.2 := by
  rw [iHo hv]
  change (a17 hv p ∈ sphere (0 : E2) 1 ∧
    (Real.sqrt 2)⁻¹ < ⟪v, a17 hv p⟫) ↔ _
  rw [f23, f21]
  have hh : (Real.sqrt 2)⁻¹ < (p.2 + 1) / Real.sqrt 2 ↔ 0 < p.2 := by
    rw [inv_eq_one_div, div_lt_div_iff_of_pos_right eeI]
    constructor <;> intro h <;> linarith
  rw [hh]
theorem iHr (hv : ‖v‖ = 1) :
    (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' ball 0 1 =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E2)) ''
        {p | p.2 = 0} := by
  have hs := qpU (E := Hemisphere.Plane v) 1
  ext y
  constructor
  · intro hy
    let p := (a17 hv).symm y
    have hp : ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 = 2 ∧ 0 < p.2 := by
      apply (iHq hv p).mp
      simpa [p] using hy
    have hpmem : p ∈ (fun x : Hemisphere.Plane v =>
        (cDf 1 (x, 0) : Hemisphere.Plane v × Real)) '' univ := by
      rw [hs]
      simpa only [one_pow, one_add_one_eq_two, mem_ofPred_eq] using hp
    obtain ⟨x, _, hx⟩ := hpmem
    change (cDf 1 (x, 0) : Hemisphere.Plane v × Real) = p at hx
    refine ⟨(x, 0), rfl, ?_⟩
    change (bGG hv (x, 0) : E2) = y
    rw [eYq, hx]
    exact (a17 hv).apply_symm_apply y
  · rintro ⟨⟨x, t⟩, ht, rfl⟩
    change t = 0 at ht
    subst t
    change (bGG hv (x, 0) : E2) ∈ _
    rw [eYq, iHq]
    have h := hs.subset ⟨x, mem_univ _, rfl⟩
    simpa only [one_pow, one_add_one_eq_two, mem_ofPred_eq] using h
private theorem iHt (hv : ‖v‖ = 1) {y : E2}
    (hy : y ∈ sphere (0 : E2) 1) :
    y ∈ ccD hv ↔ ⟪v, y⟫ ≠ (Real.sqrt 2)⁻¹ := by
  let p := (a17 hv).symm y
  have he : a17 hv p = y := (a17 hv).apply_symm_apply y
  have hn := (f23 hv p).mp (he ▸ hy)
  have hh : ⟪v, y⟫ = (p.2 + 1) / Real.sqrt 2 := by rw [← he, f21]
  have hz : p.2 = 0 ↔ ⟪v, y⟫ = (Real.sqrt 2)⁻¹ := by
    rw [hh, inv_eq_one_div, div_left_inj' eeI.ne']
    constructor <;> intro h <;> linarith
  change (p.2 ≠ 0 ∨ ‖p.1‖ < 1) ↔ _
  constructor
  · rintro (hp | hp)
    · exact fun h => hp (hz.mpr h)
    · intro hh
      have hw := hz.mpr hh
      rw [hw] at hn
      nlinarith [norm_nonneg p.1]
  · intro hh
    exact Or.inl (fun h => hh (hz.mp h))
theorem mqu (hv : ‖v‖ = 1) :
    ((fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' closedBall 0 1) ∩
        ccD hv =
      (fun p : Hemisphere.Plane v × Real => (bGG hv p : E2)) ''
        {p | p.2 = 0} := by
  rw [← iHr hv, iHp hv, iHo hv]
  ext y
  constructor
  · rintro ⟨⟨hy, hle⟩, hC⟩
    have hne := (iHt hv hy).mp hC
    exact ⟨hy, lt_of_le_of_ne hle (Ne.symm hne)⟩
  · rintro ⟨hy, hlt⟩
    exact ⟨⟨hy, hlt.le⟩, (iHt hv hy).mpr hlt.ne'⟩
theorem mqv (hv : ‖v‖ = 1) :
    closedBall (0 : E2) 1 \ ccD hv ⊆
      (fun x : Hemisphere.Plane v => (Hemisphere.toSphere hv x : E2)) '' sphere 0 1 := by
  intro y hy
  let p := (a17 hv).symm y
  have he : a17 hv p = y := (a17 hv).apply_symm_apply y
  have hn := (iHl hv p).mp (he ▸ hy.1)
  have hnot : ¬ (p.2 ≠ 0 ∨ ‖p.1‖ < 1) := hy.2
  have hw : p.2 = 0 := not_ne_iff.mp (fun h => hnot (Or.inl h))
  have hr : 1 ≤ ‖p.1‖ := le_of_not_gt (fun h => hnot (Or.inr h))
  have hr' : ‖p.1‖ = 1 := by rw [hw] at hn; nlinarith [norm_nonneg p.1]
  rw [mqt hv]
  refine ⟨?_, ?_⟩
  · rw [← he, f23, hw, hr']
    norm_num
  · rw [← he, f21, hw]
    simp [one_div]
private abbrev E1 := Qf Real (Fin 1)
private abbrev S1 := sphere (0 : E2) 1
theorem zy7
    (b : Qg (𝓡 2) (𝓡 2) E2 E2 ∞)
    (g : E1 → S1) (hgi : InjOn g (closedBall 0 1))
    (hgl : ∀ x ∈ closedBall (0 : E1) 1,
      Qh (𝓡 1) (𝓡 1) ∞ g x) :
    ∃ C : Opens E2,
      ∃ e : Qg (𝓡 2) 𝓘(Real, Hemisphere.Plane (g 0 : E2) × Real)
          C (Hemisphere.Plane (g 0 : E2) × Real) ∞,
        (b '' closedBall 0 1) ∩ C =
          (fun p => (e.symm p : E2)) '' {p | 0 ≤ p.2 ∧ p.2 ≤ 1} ∧
        (b '' ball 0 1) ∩ C =
          (fun p => (e.symm p : E2)) '' {p | 0 < p.2 ∧ p.2 < 1} ∧
        (fun x => b (g x)) '' ball (0 : E1) 1 =
          (fun p => (e.symm p : E2)) '' {p | p.2 = 0} ∧
        ((fun x => b (g x)) '' closedBall (0 : E1) 1) ∩ C =
          (fun p => (e.symm p : E2)) '' {p | p.2 = 0} ∧
        (b '' closedBall 0 1) \ C ⊆
          (fun x => b (g x)) '' sphere (0 : E1) 1 := by
  obtain ⟨J, H, hHB, mqw, _, _, hHD, mqx, hHE⟩ :=
    Normalization.zzf b g hgi hgl
  let hv := norm_eq_of_mem_sphere (g 0)
  let C₀ := ccD hv
  let e₀ := eeJ hv
  let C := foj H C₀
  let e := (a5z H C₀).trans e₀
  have jU (p : Hemisphere.Plane (g 0 : E2) × Real) :
      (e.symm p : E2) = H.symm (e₀.symm p : E2) := rfl
  have hclosed := gNT H C₀ e₀.symm hHB
    (mqq hv)
  have hopen := gNT H C₀ e₀.symm mqw
    (mqr hv)
  have aj9 := gNT H C₀ e₀.symm hHD
    (mqu hv)
  refine ⟨C, e, hclosed, hopen, ?_, aj9, ?_⟩
  · apply (H.toEquiv.injective.image_injective)
    change H '' ((fun x => b (g x)) '' ball (0 : E1) 1) =
      H '' ((fun p => (e.symm p : E2)) '' {p | p.2 = 0})
    rw [mqx, iHr hv, image_image]
    apply image_congr
    intro p _
    change (bGG hv p : E2) = H (H.symm (e₀.symm p : E2))
    rw [H.apply_symm_apply]
    rfl
  · intro y hy
    have hHy : H y ∈ closedBall (0 : E2) 1 := hHB ▸ mem_image_of_mem H hy.1
    have hnot : H y ∉ C₀ := hy.2
    have u6 := mqv hv ⟨hHy, hnot⟩
    rw [← hHE] at u6
    obtain ⟨z, hz, he⟩ := u6
    exact H.injective he ▸ hz
end Poincare.Manifold.kG.akl.Compression
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
private abbrev E2 := Qf Real (Fin 2)
private abbrev E3 := Qf Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private abbrev axis : E3 := EuclideanSpace.single 2 1
open Saddle.Nested
theorem zDj
    (d : Qb E2 S2) (hd0 : 0 ∈ d.source)
    (hd : Qi (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qi (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (fq6 : ∀ x ∈ d.source,
      height (d x) = height (d 0) - (x 0)^2 + (x 1)^2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height (d 0) = 0 := by
  let σ : Fin 2 → Real := ![-1, 1]
  have hlocal : EqOn (height ∘ d)
      (fun x => height (d 0) + ∑ i : Fin 2, σ i * (x i)^2) d.source := by
    intro x hx
    simpa [σ, Fin.sum_univ_two, sub_eq_add_neg, add_assoc] using fq6 x hx
  rw [gN3
    bYb d hd hdi hd0 hlocal]
  exact (Poincare.Analysis.Calculus.Morse.gNY
    (height (d 0)) σ (by intro i; fin_cases i <;> norm_num [σ]) 0).mpr rfl
theorem qrz
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0)
    (e : Qb E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qi (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qi (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) - (x 0)^2 + (x 1)^2)
    (d : Qb E2 S2) (hd0 : 0 ∈ d.source)
    (hd : Qi (𝓡 2) (𝓡 2) ∞ d d.source)
    (hdi : Qi (𝓡 2) (𝓡 2) ∞ d.symm d.target)
    (fq6 : ∀ x ∈ d.source,
      height (d x) = height (d 0) - (x 0)^2 + (x 1)^2)
    {s : Real} (hs : 0 < s) :
    ∃ r > 0, closedBall (0 : E2) r ⊆ d.source ∧
      (∀ x ∈ closedBall (0 : E2) r, Real.sqrt s • x ∈ e.source) ∧
      ∃ T F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y : E3, F y = T (shear (3 / 10) y)) ∧
        (∀ y : E3, inner Real v (T y) =
          inner Real v (f p) + s * (y 2 - height (d 0))) ∧
        F '' closedBall (0 : E3) 1 = T '' {y | polynomial (3 / 10) y ≤ 1} ∧
        F '' ball (0 : E3) 1 = T '' {y | polynomial (3 / 10) y < 1} ∧
        (∀ q : S2, inner Real v (F q) =
          inner Real v (f p) + s * (height q - height (d 0))) ∧
        ∀ x ∈ closedBall (0 : E2) r, F (d x) = f (e (Real.sqrt s • x)) := by
  have hp₀ := zDj d hd0 hd hdi fq6
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hfσ : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) + ∑ i : Fin 2, (![-1, 1] i : Real) * (x i)^2 := by
    intro x hx
    rw [zF x hx]
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨J, a, ha, has, _, D, axY, _, hD⟩ :=
    gN4
      hf hv p hp e he0 hep he hei ![-1, 1] hfσ
  have mrC (x : E2) (hx : x ∈ closedBall (0 : E2) a) :
      D (f (e x)) = (J x : E3) + (inner Real v (f p)-(x 0)^2+(x 1)^2) • v := by
    rw [hD x hx]
    congr 2
    simp [Fin.sum_univ_two]
    ring
  have mJ (y : E3) : inner Real axis y = y 2 := by
    simp [axis, PiLp.inner_apply]
  have mrD : (fun q : S2 => inner Real axis (shear (3 / 10) q)) = height :=
    funext (fun q => mJ (shear (3 / 10) q))
  have zDk : ∀ x ∈ d.source, inner Real axis (shear (3 / 10) (d x)) =
      inner Real axis (shear (3 / 10) (d 0)) +
        ∑ i : Fin 2, (![-1, 1] i : Real) * (x i)^2 := by
    intro x hx
    rw [mJ, mJ]
    change height (d x) = height (d 0) + _
    rw [fq6 x hx]
    simp [Fin.sum_univ_two]
    ring
  obtain ⟨J₀, b, hb, hbs, _, D₀, mrE, _, hD₀⟩ :=
    gN4
      (mrF (3 / 10)) (show ‖axis‖ = 1 by simp [axis])
      (d 0) (by rw [mrD]; exact hp₀) d hd0 rfl hd hdi ![-1, 1] zDk
  obtain ⟨H, bqD, hH⟩ := Saddle.qrH hv
    (inner Real v (f p)-s*(height (d 0)+1)) hs J₀ J
  let T := (D₀.trans H).trans D.symm
  let F := (shear (3 / 10)).trans T
  have hT (y : E3) : T y = D.symm (H (D₀ y)) := rfl
  have hF (y : E3) : F y = T (shear (3 / 10) y) := rfl
  have hDi (y : E3) : inner Real v (D.symm y) = inner Real v y := by
    simpa only [D.apply_symm_apply] using (axY (D.symm y)).symm
  have zDl (y : E3) : D₀ y 2 = y 2 := by
    simpa only [mJ] using mrE y
  have cvP (y : E3) : inner Real v (T y) =
      inner Real v (f p)+s*(y 2-height (d 0)) := by
    rw [hT, hDi, bqD, zDl]
    ring
  let r := min b (a / Real.sqrt s)
  have hr : 0 < r := lt_min hb (div_pos ha hroot)
  have hrb : closedBall (0 : E2) r ⊆ closedBall (0 : E2) b :=
    closedBall_subset_closedBall (min_le_left _ _)
  have jg (x : E2) (hx : x ∈ closedBall (0 : E2) r) :
      Real.sqrt s • x ∈ closedBall (0 : E2) a := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hroot]
    have hx' := mem_closedBall_zero_iff.mp hx
    have hra : Real.sqrt s*r ≤ a := by
      have := (le_div_iff₀ hroot).mp (min_le_right b (a / Real.sqrt s))
      linarith
    exact (mul_le_mul_of_nonneg_left hx' hroot.le).trans hra
  have himage (K : Set E3) : F '' K = T '' (shear (3 / 10) '' K) := image_comp T _ K
  refine ⟨r, hr, (fun x hx => hbs (hrb hx)), (fun x hx => has (jg x hx)),
    T, F, hF, cvP, ?_, ?_, (fun q => cvP (shear (3 / 10) q)), ?_⟩
  · rw [himage, mrG]
  · rw [himage, mrH]
  · intro x hx
    rw [hF, hT, hD₀ x (hrb hx), hH]
    have halg : inner Real v (f p)-s*(height (d 0)+1)+
        s*(inner Real axis (shear (3 / 10) (d 0))+
          ∑ i : Fin 2, (![-1, 1] i : Real)*(x i)^2+1) =
        inner Real v (f p)-((Real.sqrt s • x) 0)^2+((Real.sqrt s • x) 1)^2 := by
      rw [mJ]
      change inner Real v (f p)-s*(height (d 0)+1)+s*(height (d 0)+_+1) = _
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_mul, one_mul, PiLp.smul_apply, smul_eq_mul, mul_pow,
        Real.sq_sqrt hs.le]
      ring
    rw [halg, ← mrC (Real.sqrt s • x) (jg x hx), D.symm_apply_apply]
def dr9 : E2 ≃ₗᵢ[Real] E2 where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 ![-x 0, x 1]‖ = ‖x‖
    have h1 := EuclideanSpace.real_norm_sq_eq x
    have h2 := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 ![-x 0, x 1])
    simp only [Fin.sum_univ_two] at h1 h2
    simp at h2
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 ![-x 0, x 1])]
@[simp] theorem afuE (x : E2) :
    dr9 x = WithLp.toLp 2 ![-x 0, x 1] := rfl
@[simp] theorem mqL (t s : Real) (i : Fin 2) :
    dr9 (ahp.aUW t i s) =
      ahp.aUW t (Equiv.swap (0 : Fin 2) 1 i) s := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [ahp.aUW, ahp.a9v,
      ahp.b2L]
def bYh (d : Qb E2 S2) :
    Qb E2 S2 :=
  dr9.toHomeomorph.toOpenPartialHomeomorph.trans d
@[simp] theorem iHC
    (d : Qb E2 S2) (x : E2) :
    bYh d x = d (dr9 x) := rfl
@[simp] theorem j6z
    (d : Qb E2 S2) (x : E2) :
    x ∈ (bYh d).source ↔ dr9 x ∈ d.source := by
  change (x ∈ (univ : Set E2) ∧ dr9 x ∈ d.source) ↔ _
  simp
@[simp] theorem iHB (d : OpenPartialHomeomorph E2 S2) :
    bYh d 0 = d 0 := by
  rw [iHC, map_zero]
theorem qrA (d : Qb E2 S2)
    (hd : Qi (𝓡 2) (𝓡 2) ∞ d d.source) :
    Qi (𝓡 2) (𝓡 2) ∞ (bYh d)
      (bYh d).source :=
  hd.comp dr9.toContinuousLinearEquiv.toDiffeomorph.contMDiff.contMDiffOn
    (fun x hx => (j6z d x).mp hx)
theorem qrB (d : Qb E2 S2)
    (hdi : Qi (𝓡 2) (𝓡 2) ∞ d.symm d.target) :
    Qi (𝓡 2) (𝓡 2) ∞ (bYh d).symm
      (bYh d).target :=
  dr9.symm.toContinuousLinearEquiv.toDiffeomorph.contMDiff.comp_contMDiffOn
    (hdi.mono inter_subset_left)
theorem zC2
    (d : Qb E2 S2) (h : S2 → Real)
    (zF : ∀ x ∈ d.source, h (d x) = h (d 0) - (x 0)^2 + (x 1)^2) :
    ∀ x ∈ (bYh d).source,
      h (bYh d x) =
        h (bYh d 0) - (x 0)^2 + (x 1)^2 := by
  intro x hx
  rw [iHC, iHB,
    zF _ ((j6z d x).mp hx)]
  simp
@[simp] theorem afuF
    (d : Qb E2 S2) (r t : Real) (i : Fin 2) :
    ahp.bM1 (bYh d) r t i =
      ahp.bM1 d r t (Equiv.swap (0 : Fin 2) 1 i) := by
  simp only [ahp.bM1, image_image,
    iHC, mqL]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 2)) = 2) := ⟨by simp⟩
theorem fqG
    (f : sphere (0 : Qf Real (Fin 2)) 1 -> Qf Real (Fin 2))
    (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    ∃ F : Qg (𝓡 2) (𝓡 2)
        (Qf Real (Fin 2)) (Qf Real (Fin 2)) ∞,
      F '' sphere (0 : Qf Real (Fin 2)) 1 = range f := by
  let e := Complex.orthonormalBasisOneI.repr
  let o := Orientation.map (Fin 2) e.toLinearEquiv Complex.orientation
  obtain ⟨n, p, hp, akM⟩ := Plane.zuN e o f hf
  obtain ⟨d, hd, aZL, aC5⟩ :=
    Plane.zuO e o p hp
  obtain ⟨δ, hδ, hδd⟩ := exists_between hd
  obtain ⟨ρ, hρ, _, _, htail, hbound, hder⟩ := Plane.moZ hδ
  obtain ⟨A, _, hA⟩ := akM δ hδ (hδd.trans aZL) ρ hρ htail hbound hder
  obtain ⟨B, hB⟩ := aC5 δ hδ hδd ρ hρ htail hbound hder
  refine ⟨B.trans A.symm, ?_⟩
  change (fun x => A.symm (B x)) '' sphere (0 : EuclideanSpace Real (Fin 2)) 1 = range f
  rw [← image_image A.symm B, hB, ← hA]
  exact A.toEquiv.symm_image_image _
end Poincare.Manifold.kG
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] (T : azB E)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
theorem duR {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    T.ad3 s ∩ (T.marked 2).space = {s.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  rw [T.fwQ]
  apply (T.marked 2).e12 hs
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hcard]
    exact T.gWv ht)).symm
theorem m1d {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    s ∉ (T.marked 1).faces := by
  intro hsB
  have hbound := T.m1e ((T.iWv hs).mp hsB)
  omega
theorem iWw {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    T.ad3 s ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have h := T.kmc hs (T.m1d hs hcard)
  exact eq_empty_iff_forall_notMem.mpr (fun _ hx => h.subset ⟨hx.1.1, hx.2⟩)
theorem iWu {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    ∃ F : ℝ → E, fF F I ∧ InjOn F I ∧
      F '' I = T.ad3 s ∧ F 0 = s.centroid ℝ id ∧
      (∀ r ∈ I, F r ∈ T.ak6 s ↔ r ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ p : (T.marked 2).vertices, (p : E) ∈ s → ∀ r ∈ I,
        0 ≤ T.height p (F r) ↔ 0 ≤ r) ∧
      ∀ p : (T.marked 2).vertices, (p : E) ∈ s → ∀ r ∈ I,
        T.height p (F r) ≤ 0 ↔ r ≤ 0 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).ala hs hp0⟩
  have hps : (p : E) ∈ s := hp0
  let N := T.ambient.m6 s
  have hsB := T.m1d hs hcard
  have hN : T.ad3 s = N.space := T.rey hs hsB
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, _, hpair, _, ace⟩ :=
    T.iWx hs hcard
  have hQ : T.ak6 s = {t.centroid ℝ id, u.centroid ℝ id} :=
    (T.rez hs hsB).trans ace
  have hzero : T.ad3 s ∩ {x | T.height p x = 0} = {s.centroid ℝ id} := by
    rw [← T.duR hs hcard]
    ext x
    exact and_congr_right (fun hx => T.cpQ p hps hx)
  let ell : C3 →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    norm_num [ell] at hz
  have ab8 {v : Finset E} (hv : v ∈ T.ambient.faces)
      (hsv : s ⊆ v) : v ∈ (T.ambient.jZ p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have eiQ : ∀ x ∈ s, ell (T.chart p x) = 0 := by
    intro x hx
    change T.height p x = 0
    have hxS := (T.marked 2).subset_space hs hx
    exact (T.height_eq_zero_iff p
      ((T.ambient.jZ p).subset_space (ab8 (T.arG 2 hs) Subset.rfl) hx)
      (T.eD1 hxS)).mpr hxS
  have hsign := (T.bBx p).cWc
    (T.star_injective p) (ab8 (T.arG 2 hs) Subset.rfl)
    (ab8 ht hst) (ab8 hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell eiQ
  obtain ⟨F, hF, hi, him, h0, lW, hpos, hneg⟩ :=
    PoincareMT.aY.kmd (hN.symm ▸ hpair) (T.height p)
      (T.dZP p hps) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_, ?_⟩
  · simpa only [hQ] using lW
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := him.subset (mem_image_of_mem F hr)
    exact (T.iWy q p (F r)
      (T.cEk q hqs hx) (T.cEk p hps hx)).trans
      (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.ad3 s := him.subset (mem_image_of_mem F hr)
    exact (T.m1f q p
      (T.cEk q hqs hx) (T.cEk p hps hx)).trans
      (hneg r hr)
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] (T : azB E)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
open Classical in
theorem m1y {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2) :
    let : Fintype T.ambient.faces := T.finite.fintype
    c8 P2 (T.ambient.m6 s).space
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pS : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hs hps⟩
  obtain ⟨n, P, hPi, hP, hPs⟩ := T.ambient.m0E
    T.finite (show Module.finrank ℝ C3 = 3 by simp)
    (T.arG 2 hs) hscard hps (T.chart pS)
    (T.bBx pS) (T.star_injective pS) (T.dJG pS)
  exact T.ambient.m0F
    (T.arG 2 hs) P hPi hP hPs
omit [FiniteDimensional ℝ E] in
theorem reN (p : (T.marked 2).vertices)
    (hpB : (p : E) ∈ (T.marked 1).space) :
    ∃ f : E → P2, ((T.marked 1).jZ p).n9 f ∧
      InjOn f ((T.marked 1).jZ p).space ∧
      f p ∈ interior (f '' ((T.marked 1).jZ p).space) ∧
      ∀ x, f x = ((T.chart p x).1.2, (T.chart p x).2) := by
  have oq := T.kml p hpB
  have hp : (p : E) ∈ (T.marked 1).vertices := by
    apply T.ambient.bNj (T.marked 1)
      (T.arG 1) (T.arG 2 p.property) (x := (p : E))
    · simp
    · exact hpB
  let pi : C3 →L[ℝ] P2 :=
    { toFun := fun z ↦ (z.1.2, z.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by fun_prop }
  let f : E → P2 := pi ∘ T.chart p
  let j : P2 → C3 := fun z ↦ ((0, z.1), z.2)
  have hj : Continuous j := by fun_prop
  have ab8 := T.ambient.f6a (T.marked 1)
    T.finite (T.arG 1) (T.cWv 1) hp
  have hle : (T.marked 1).jZ p ≤ T.ambient.jZ p :=
    fun _ hs ↦ ⟨T.arG 1 hs.1, T.arG 1 hs.2⟩
  have adH {x : E} (hx : x ∈ ((T.marked 1).jZ p).space) :
      j (f x) = T.chart p x := by
    have hx' := ab8.subset hx
    have hz := (oq.2 x hx'.1).mp hx'.2
    exact Prod.ext (Prod.ext hz.symm rfl) rfl
  have aJo : (p : E) ∈ ((T.marked 1).jZ p).space := by
    apply ((T.marked 1).jZ p).vertices_subset_space
    have a7e : {(p : E)} ∈ (T.marked 1).faces := hp
    exact ⟨a7e, by simpa using a7e⟩
  refine ⟨f, (show ((T.marked 1).jZ p).n9 (T.chart p) from
    fun _ hs ↦ T.bBx p _ (hle hs)).postcomp pi.toContinuousAffineMap, ?_, ?_,
      fun _ ↦ rfl⟩
  · intro x hx y hy hxy
    exact T.star_injective p (ab8.subset hx).1 (ab8.subset hy).1
      ((adH hx).symm.trans ((congrArg j hxy).trans (adH hy)))
  · have hsub : j ⁻¹' interior (T.chart p '' (T.ambient.jZ p).space) ⊆
        f '' ((T.marked 1).jZ p).space := by
      intro z hz
      obtain ⟨x, hx, hfx⟩ := interior_subset hz
      have hxB : x ∈ (T.marked 1).space := (oq.2 x hx).mpr (by rw [hfx])
      refine ⟨x, ab8.symm.subset ⟨hx, hxB⟩, ?_⟩
      change pi (T.chart p x) = z
      rw [hfx]
      exact Prod.ext rfl rfl
    apply interior_maximal hsub (isOpen_interior.preimage hj)
    change j (f p) ∈ interior (T.chart p '' (T.ambient.jZ p).space)
    rw [adH aJo]
    exact T.dJG p
open Classical in
theorem reO {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hsB : s ∈ (T.marked 1).faces)
    (hscard : s.card = 2) :
    let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
    ∃ t ∈ (T.marked 1).faces, ∃ v ∈ (T.marked 1).faces,
      s ⊆ t ∧ s ⊆ v ∧ t.card = 3 ∧ v.card = 3 ∧ t ≠ v ∧
      c8 ℝ ((T.marked 1).m6 s).space
        {t.centroid ℝ id, v.centroid ℝ id} ∧
      (((T.marked 1).m6 s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, v.centroid ℝ id} := by
  classical
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  obtain ⟨p, hps⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let pS : (T.marked 2).vertices := ⟨p, (T.marked 2).ala hs hps⟩
  obtain ⟨f, hf, hi, hint, _⟩ :=
    T.reN pS ((T.marked 1).subset_space hsB hps)
  have hcard : s.card = Module.finrank ℝ P2 := by simpa using hscard
  obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, aJ2⟩ :=
    (T.marked 1).iXm (T.aDd 1)
      hsB hcard hps f hf hi hint
  have d9g : t.card = 3 := by simpa using htc
  have bY2 : v.card = 3 := by simpa using hvc
  let S := (T.marked 1).jZ p
  let : Fintype S.faces := (bnr (T.aDd 1) p).fintype
  have hbound : ∀ u ∈ S.faces, u.card ≤ 2 + 1 := by
    intro u hu
    simpa using hf.cwR hi hu
  have aEF {u : Finset E} (hu : u ∈ (T.marked 1).faces) (hsu : s ⊆ u) :
      u ∈ S.faces := ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
  have ays : S.m6 s = (T.marked 1).m6 s :=
    (T.marked 1).kmq S
      (fun _ hu ↦ hu.1) s (fun _ hu hsu ↦ aEF hu hsu)
  have hpair := S.dgQ hbound
    (aEF hsB Subset.rfl) (aEF ht hst) (aEF hv hsv)
    hscard d9g bY2 hst hsv htv (fun u hu hsu huc ↦ aJ2 u hu.1 hsu (by simpa using huc))
  have ace := S.ef6 hbound
    (aEF hsB Subset.rfl) (aEF ht hst) (aEF hv hsv)
    hscard d9g bY2 hst hsv (fun u hu hsu huc ↦ aJ2 u hu.1 hsu (by simpa using huc))
  rw [ays] at hpair ace
  exact ⟨t, ht, v, hv, hst, hsv, d9g, bY2, htv, hpair.1, ace⟩
open Classical in
theorem gbu
    (p : (T.marked 2).vertices) {s t : Finset E} (hps : (p : E) ∈ s)
    (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2)
    (ht : t ∈ T.ambient.faces) (htcard : t.card = 3) (hst : s ⊆ t)
    (A : C3 →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hzero : ∀ x ∈ t, A (T.chart p x) = 0) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∧
      v.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∧
      A (T.chart p (u.centroid ℝ id)) < 0 ∧ 0 < A (T.chart p (v.centroid ℝ id)) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  have h3 : Module.finrank ℝ C3 = 3 := by simp
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huv, _⟩ :=
    T.ambient.iXm T.finite ht
      (htcard.trans h3.symm) (hst hps) (T.chart p)
      (T.bBx p) (T.star_injective p) (T.dJG p)
  have b3F : u.card = 4 := by simpa only [h3] using huc
  have bY2 : v.card = 4 := by simpa only [h3] using hvc
  have ab8 {w : Finset E} (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w ∈ (T.ambient.jZ p).faces :=
    ⟨hw, by simpa only [Finset.insert_eq_of_mem (htw (hst hps))] using hw⟩
  have hsign := (T.bBx p).cWc (T.star_injective p)
    (ab8 ht Subset.rfl) (ab8 hu htu) (ab8 hv htv)
    (htcard.trans h3.symm) huc hvc htu htv huv A hA hzero
  have hmark {w : Finset E} (hw : w ∈ T.ambient.faces) (htw : t ⊆ w)
      (hwc : w.card = 4) : w.centroid ℝ id ∈
      ((T.ambient.m6 s).link (s.centroid ℝ id)).space := by
    apply T.ambient.gWx (T.arG 2 hs) hw (hst.trans htw)
    intro he
    rw [he, hwc] at hscard
    omega
  rcases hsign with h | h
  · exact ⟨u, hu, v, hv, htu, htv, b3F, bY2, hmark hu htu b3F,
      hmark hv htv bY2, h.1, h.2⟩
  · exact ⟨v, hv, u, hu, htv, htu, bY2, b3F, hmark hv htv bY2,
      hmark hu htu b3F, h.2, h.1⟩
end Geometry.SimplicialComplex.azB
end
section
open Set Metric
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qe E] (T : azB E)
local notation "C3" => ((ℝ × ℝ) × ℝ)
open Classical in
noncomputable def aiQ (p : (T.marked 2).vertices) : SimplicialComplex ℝ E :=
  let : Fintype T.ambient.faces := T.finite.fintype
  T.ambient.m6 {(p : E)}
theorem reP (p : (T.marked 2).vertices) :
    (T.aiQ p).space ⊆ (T.ambient.jZ p).space :=
  T.kmp p (Finset.mem_singleton_self _)
theorem kmo (p : (T.marked 2).vertices) :
    (T.aiQ p).faces.Finite ∧ (p : E) ∈ (T.aiQ p).vertices ∧
      (T.aiQ p).jZ p = T.aiQ p ∧
      (T.aiQ p).n9 (T.chart p) ∧
      InjOn (T.chart p) (T.aiQ p).space ∧
      T.chart p p ∈ interior (T.chart p '' (T.aiQ p).space) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  let S := T.ambient.jZ p
  have hpK : (p : E) ∈ T.ambient.vertices := T.arG 2 p.property
  have hN : N.faces.Finite := T.ambient.cwl {p.val}
  have hpN : (p : E) ∈ N.vertices := by
    simpa only [N, aiQ, Finset.centroid_singleton, id_eq] using
      T.ambient.blJ hpK
  have bUJ : N.jZ p = N := by
    simpa only [N, aiQ, Finset.centroid_singleton, id_eq] using
      T.ambient.bpt hpK
  have hNS := T.reP p
  have hf : N.n9 (T.chart p) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ :=
      T.ambient.bHa hpK hs
    obtain ⟨a, ha⟩ := T.bBx p t ht
    exact ⟨a, fun _ hx => ha (hst hx)⟩
  have hi : InjOn (T.chart p) N.space := (T.star_injective p).mono hNS
  let K' := T.ambient.aaB
  have hK' : K'.faces.Finite := T.ambient.buk
  have hpK' : (p : E) ∈ K'.vertices :=
    (T.ambient.bbp {p.val}) hpN
  have hNs : N = K'.jZ p :=
    T.ambient.bNp hpK
  obtain ⟨r, hr, hrN⟩ := K'.b3e hK' hpK'
  have iJ : S.space ∩ ball (p : E) r ⊆ N.space := by
    intro x hx
    rw [hNs]
    apply hrN
    refine ⟨?_, hx.2⟩
    rw [T.ambient.azA.aaN]
    exact T.mJH p hx.1
  have hSc := S.adC (bnr T.finite p)
  have hfc : ContinuousOn (T.chart p) S.space :=
    (T.bBx p).continuousOn (bnr T.finite p)
  have hbad : IsClosed (T.chart p '' (S.space \ ball (p : E) r)) :=
    ((hSc.diff isOpen_ball).image_of_continuousOn (hfc.mono sdiff_subset)).isClosed
  have hpS : (p : E) ∈ S.space := hNS (N.vertices_subset_space hpN)
  have aSL : T.chart p p ∉ T.chart p '' (S.space \ ball (p : E) r) := by
    rintro ⟨x, hx, hxp⟩
    have he := T.star_injective p hx.1 hpS hxp
    exact hx.2 (he ▸ mem_ball_self hr)
  have hsub : interior (T.chart p '' S.space) \
      T.chart p '' (S.space \ ball (p : E) r) ⊆ T.chart p '' N.space := by
    rintro y ⟨hy, hnot⟩
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    have hxb : x ∈ ball (p : E) r := by
      by_contra hn
      exact hnot ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨x, iJ ⟨hx, hxb⟩, rfl⟩
  exact ⟨hN, hpN, bUJ, hf, hi,
    interior_maximal hsub (isOpen_interior.inter hbad.isOpen_compl)
      ⟨T.dJG p, aSL⟩⟩
theorem cpR (p : (T.marked 2).vertices) :
    T.aCI {(p : E)} = (T.aiQ p).space ∩ (T.marked 2).space := by
  change ((T.aiQ p).space ∩ (T.marked 0).space) ∩ (T.marked 2).space = _
  rw [inter_assoc, inter_eq_right.mpr T.eD1]
theorem cWy (p : (T.marked 2).vertices) :
    T.ak6 {(p : E)} ∩ (T.marked 2).space =
      (T.aCI {(p : E)} ∩ ((T.aiQ p).link p).space) ∪
        (T.aCI {(p : E)} ∩ (T.marked 1).space) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  have ace : (N.link p).space ⊆ N.space :=
    zV (show N.link p ≤ N from fun _ hs => hs.1)
  have lW : T.ak6 {(p : E)} =
      ((N.link p).space ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) := by
    dsimp only [ak6]
    rw [Finset.centroid_singleton]
    rfl
  rw [lW, T.cpR]
  ext x
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact Or.inl ⟨⟨ace hx.1, hxD⟩, hx.1⟩
    · exact Or.inr ⟨⟨hx.1, hxD⟩, hx.2⟩
  · rintro (hx | hx)
    · exact ⟨Or.inl ⟨hx.2, T.eD1 hx.1.2⟩, hx.1.2⟩
    · exact ⟨Or.inr ⟨hx.1.1, hx.2⟩, hx.1.2⟩
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem j3.abyi
    {X E ι κ : Type*} [Qd X] [T2Space X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qe E] [Finite κ]
    {e : ι → Qb X V3} {L : Set X} (he : j3 e L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    {W : Set X} (hW : IsOpen W) (hqW : MapsTo q I W)
    (U : Fin 2 → Set X) (hU : ∀ i, IsOpen (U i))
    (hU0 : q 0 ∈ U 0) (hU1 : q 1 ∈ U 1)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space)
    (A : κ → SimplicialComplex ℝ E) (hA : ∀ i, (A i).faces.Finite)
    (hAK : ∀ i, (A i).space ⊆ K.space) (a : κ)
    (hAa : MapsTo f (A a).space (q '' I)) :
    ∃ (R : SimplicialComplex ℝ E) (B : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ i, B i ≤ R ∧ (B i).space = (A i).space ∧
        ∀ t ∈ R.faces, (∀ v ∈ t, v ∈ (B i).vertices) → t ∈ (B i).faces) ∧
      ∀ p ∈ (B a).vertices, ∃ G : Qb X V3,
        MapsTo f (R.jZ p).space G.source ∧
        (R.jZ p).n9 (G ∘ f) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧ G.source ⊆ W ∧
        ((G.source ⊆ Lᶜ ∧ ∃ v : V3, v ≠ 0 ∧
          ∀ y ∈ G.source, y ∈ q '' I ↔ ∃ r : ℝ, G y = r • v) ∨
        ∃ (i : Fin 2) (A : V3 →L[ℝ] ℝ) (v : V3),
          G.source ⊆ U i ∧ A v = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
          (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
          ∀ y ∈ G.source,
            y ∈ q '' I ↔ ∃ r : ℝ, r ≤ 0 ∧ G y = r • v) := by
  classical
  choose G hpoint lV hcase using fun x : X =>
    he.abyG hq hqi hzero hone kZ hW hqW U hU hU0 hU1 x
  obtain ⟨R, B, hR, hRK, hB, ac6⟩ :=
    hf.egu K hK (fun z => G (f z))
      (fun z => lV (f z)) (fun z => hpoint (f z)) A hA hAK
  refine ⟨R, B, hR, hRK, hB, ?_⟩
  intro p hp
  have hpR : p ∈ R.vertices := (hB a).1 hp
  have aJo : p ∈ (R.jZ p).space := by
    apply (R.jZ p).vertices_subset_space
    change {p} ∈ R.faces ∧ insert p {p} ∈ R.faces
    exact ⟨hpR, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ R.faces from hpR)⟩
  have abyK : f p ∈ q '' I :=
    hAa ((hB a).2.1.subset ((B a).vertices_subset_space hp))
  obtain ⟨z, hsource, n8⟩ := ac6 p hpR
  rcases hcase (f z) with aso | ⟨hGW, hpair⟩
  · exact False.elim ((aso (hsource aJo)) abyK)
  · exact ⟨G (f z), hsource, n8, lV (f z), hGW, hpair⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abCf
    (h : Qb E E) (hh : h ∈ jz E)
    (ell m : E →ᴬ[ℝ] ℝ) (n n' : E) (B : E →ᴬ[ℝ] E)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (s : Set E) (hs : Convex ℝ s) (hne : s.Nonempty) (hsource : s ⊆ h.source)
    (hspan : (affineSpan ℝ s : Set E) = {y | ell y = 0})
    (kH : ∀ y ∈ h.source, 0 ≤ m (h y) ↔ 0 ≤ ell y)
    (hagree : EqOn h B s) (x : h.source) (hx : (x : E) ∈ intrinsicInterior ℝ s) :
    aIV h hh x =
      SignType.sign (LinearMap.det (du2 ell n n' B).toAffineMap.linear) := by
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : ell.contLinear n = 0 := congrArg (fun L : E →ₗ[ℝ] ℝ => L n) he
    rw [hn] at hz
    norm_num at hz
  have hm : m.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : m.contLinear n' = 0 := congrArg (fun L : E →ₗ[ℝ] ℝ => L n') he
    rw [hn'] at hz
    norm_num at hz
  have hfr := h.aN7 m hm
    (fun y hy => (kH y hy).symm)
  have abCg := (OpenPartialHomeomorph.refl E).aN7
    ell hell (K := {y | 0 ≤ ell y}) (fun _ _ => Iff.rfl)
  have hz (y : E) (hy : y ∈ s) : ell y = 0 := by
    have := mem_affineSpan ℝ hy
    rwa [← SetLike.mem_coe, hspan] at this
  have hzero : EqOn (m.toAffineMap.comp B.toAffineMap) (AffineMap.const ℝ E 0) s := by
    intro y hy
    change m (B y) = 0
    rw [← hagree hy]
    exact (hfr.apply_mem_iff (hsource hy)).mpr
      ((abCg.apply_mem_iff (mem_univ y)).mp (hz y hy))
  have hB : ∀ y, ell y = 0 → m (B y) = 0 := by
    intro y hy
    apply AffineMap.eqOn_affineSpan hzero
    rwa [hspan]
  have hi : InjOn B {y | ell y = 0} := by
    rw [← hspan]
    apply B.toAffineMap.bYI hs hne
    intro y hy z hz' heq
    exact h.injOn (hsource hy) (hsource hz')
      ((hagree hy).trans (heq.trans (hagree hz').symm))
  obtain ⟨y, hy, hyx⟩ := mem_intrinsicInterior.mp hx
  obtain ⟨U, hU, hUi⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((↑) ⁻¹' s : Set (affineSpan ℝ s))))
  have hxU : (x : E) ∈ U := by
    rw [← hyx]
    change y ∈ (Subtype.val : affineSpan ℝ s → E) ⁻¹' U
    rwa [hUi]
  have hUs : ∀ z ∈ U, ell z = 0 → z ∈ s := by
    intro z hzU hz0
    have hzs : z ∈ affineSpan ℝ s := by rwa [← SetLike.mem_coe, hspan]
    have hzi : (⟨z, hzs⟩ : affineSpan ℝ s) ∈ interior ((↑) ⁻¹' s) := by
      rw [← hUi]
      exact hzU
    exact (interior_subset hzi : (⟨z, hzs⟩ : affineSpan ℝ s) ∈ (↑) ⁻¹' s)
  let r := h.restr U
  have hr : r ∈ jz E := closedUnderRestriction' hh hU
  have hxr : (x : E) ∈ r.source := ⟨x.property, by simpa [hU.interior_eq] using hxU⟩
  have hx0 := hz x (intrinsicInterior_subset hx)
  have hsign := rgO r hr ell m n n' B hn hn'
    hB hi (fun z hz => kH z hz.1)
    (fun z hz he => hagree (hUs z (interior_subset hz.2) he)) ⟨x, hxr⟩ hx0
  exact (kl0 h hh hU ⟨x, hxr⟩).symm.trans hsign
theorem abB5
    (b : Module.Basis (Fin 3) ℝ E)
    (h : Qb E E) (hh : h ∈ jz E)
    (ell m : E →ᴬ[ℝ] ℝ) (n n' : E) (B : E →ᴬ[ℝ] E)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (s : Set E) (hs : Convex ℝ s) (hne : s.Nonempty) (hsource : s ⊆ h.source)
    (hspan : (affineSpan ℝ s : Set E) = {y | ell y = 0})
    (kH : ∀ y ∈ h.source, 0 ≤ m (h y) ↔ 0 ≤ ell y)
    (hagree : EqOn h B s) (x : h.source) (hx : (x : E) ∈ intrinsicInterior ℝ s)
    (p : Fin 3 → E) (hp : ∀ i, p i ∈ s) :
    aIV h hh x * SignType.sign (b.det ![p 1 - p 0, p 2 - p 0, n]) =
      SignType.sign (b.det ![B (p 1) - B (p 0), B (p 2) - B (p 0), n']) := by
  have hp0 (i : Fin 3) : ell (p i) = 0 := by
    have hi := mem_affineSpan ℝ (hp i)
    rwa [← SetLike.mem_coe, hspan] at hi
  rw [abCf h hh ell m n n' B hn hn'
    s hs hne hsource hspan kH hagree x hx,
    abCb b ell n n' B hn p hp0,
    sign_mul]
end Geometry
end
section
open PreAbstractSimplicialComplex.afK AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qe E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
local notation "L" => K.lJ.toPreAbstractSimplicialComplex
noncomputable local instance : Qe K.vertices := Classical.decEq _
open Classical in
theorem abCR
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (abz : ∀ v : K.vertices,
      (K.aaQ {v.val}).lJ.pZ.Preconnected)
    (number : K.vertices ↪ ℕ)
    (p : Triangle L → Fin 3 → K.vertices) (hp : ∀ t, Function.Injective (p t))
    (himage : ∀ t, Finset.univ.image (p t) = t.val)
    (aj4 : ∀ t, StrictMono (number ∘ p t))
    (sigma : Triangle L → ZMod 2)
    (hcancel : ∀ t u : Triangle L, t ≠ u → ∀ s : Edge L,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (k9 : ∀ e : Edge L, (azV L e).card = 2) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (cxd L p hp himage sigma * bKq L k9))) =
      Fintype.card K.vertices := by
  let rho := cxd L p hp himage sigma * bKq L k9
  let start := cdi L p hp himage sigma
  have hstep (d : br4 L) : start (rho d) = start d :=
    rhe L number p hp himage aj4 sigma hcancel k9 d
  have amZ {d f : br4 L} (h : rho.SameCycle d f) : start d = start f := by
    obtain ⟨n, _, _, hn⟩ := h.exists_pow_eq rho
    have hpow : ∀ n : ℕ, start ((rho ^ n) d) = start d := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
    rw [← hn, hpow]
  let q : Quotient (Equiv.Perm.SameCycle.setoid rho) → K.vertices :=
    Quotient.lift start (fun _ _ h => amZ h)
  have hqi : Function.Injective q := by
    intro x y h
    induction x using Quotient.inductionOn with
    | h d =>
      induction y using Quotient.inductionOn with
      | h f =>
        apply Quotient.sound
        exact K.abCS hpure
          (by intro v; convert! abz v) number p hp himage aj4 sigma hcancel k9 d f h
  have hqs : Function.Surjective q := by
    intro v
    obtain ⟨t, ht, hvt, hcard⟩ := hpure {v.val} (K.mem_vertices.mp v.property)
    let T : Triangle K.toPreAbstractSimplicialComplex := ⟨t, ht, hcard⟩
    let t' : Triangle L := (K.aFD 3).symm T
    have hv : v ∈ t'.val := by
      apply (Finset.mem_map' (Function.Embedding.subtype _)).mp
      change v.val ∈ t'.val.map (Function.Embedding.subtype _)
      rw [show t'.val.map (Function.Embedding.subtype _) = T.val from K.bQX 3 T]
      exact hvt (Finset.mem_singleton_self _)
    obtain ⟨d, _, hd⟩ := rhf L p hp himage sigma t' v hv
    exact ⟨Quotient.mk _ d, hd⟩
  exact (Nat.card_congr (Equiv.ofBijective q ⟨hqi, hqs⟩)).trans Nat.card_eq_fintype_card
end Geometry.SimplicialComplex
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abCe
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (c : A.lJ.pZ.ConnectedComponent)
    {R C F T : Set X} (HC : (A.abX c).space ≃ₜ T)
    (hTF : T ⊆ F) (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    let J := A.abX c
    let Z := dJM e hcover lV (R \ C)
    let f : C(J.space, (R \ C : Set X)) :=
      ⟨fun z => ⟨HC z, hFU (hTF (HC z).property)⟩,
        (continuous_subtype_val.comp HC.continuous).subtype_mk _⟩
    let V : ι → Set J.space := fun i => {z | (f z : X) ∈ (e i).source}
    PathConnectedSpace J.space ∧ LocallyPathConnectedSpace J.space ∧
      PathConnectedSpace T ∧ LocallyPathConnectedSpace T ∧
      (∀ a gamma, FundamentalGroup.map f a gamma = 1) ∧
      ∃ (a0 : J.space) (L : C(J.space, Z.TotalSpace)),
        L a0 = (⟨f a0, (⟨1, one_ne_zero⟩ : buv)⟩ : Z.TotalSpace) ∧
        (∀ z, Z.proj (L z) = f z) ∧
        (∃ sigma : C(T, Z.TotalSpace),
          (∀ y, sigma y = L (HC.symm y)) ∧
          ∀ y, Z.proj (sigma y) = ⟨y, hFU (hTF y.property)⟩) ∧
        (∀ i, IsOpen (V i)) ∧
        ∃ label : ∀ i, LocallyConstant (V i) buv,
          (∀ i y, label i y = ((Z.localTriv i) (L y)).2) ∧
          ∀ i j y (hi : y ∈ V i) (hj : y ∈ V j),
            (label j ⟨y, hj⟩).val =
              a8o e lV i j ⟨f y, hi, hj⟩ *
                (label i ⟨y, hi⟩).val := by
  let J := A.abX c
  let f : C(J.space, (R \ C : Set X)) :=
    ⟨fun z => ⟨HC z, hFU (hTF (HC z).property)⟩,
      (continuous_subtype_val.comp HC.continuous).subtype_mk _⟩
  obtain ⟨hpc, mNY, m3e, m3f, fxk, a0, L, iX2, hL,
    sigma, bKk, oO⟩ :=
    abDj e hcover lV A hA c HC hTF hFU hloops
  have ae0 := abDk e hcover lV (R \ C) f L hL
  exact ⟨hpc, mNY, m3e, m3f, fxk, a0, L, iX2, hL,
    ⟨sigma, bKk, oO⟩, ae0⟩
end PoincareMT.aY
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.c5x
abbrev Plane := Fin 2 → ℝ
abbrev Ambient := Plane × ℝ
def rectangle : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
noncomputable def eD7 (i : Fin 4) : (ℝ × ℝ) →ᴬ[ℝ] Ambient := by
  let x := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let t := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let p := AffineMap.const ℝ (ℝ × ℝ) (1 : ℝ)
  let n := AffineMap.const ℝ (ℝ × ℝ) (-1 : ℝ)
  let f : Fin 4 → (ℝ × ℝ) →ᵃ[ℝ] Ambient :=
    ![(AffineMap.pi ![x, n]).prod t, (AffineMap.pi ![p, x]).prod t,
      (AffineMap.pi ![x, p]).prod t, (AffineMap.pi ![n, x]).prod t]
  exact ⟨f i, (f i).continuous_of_finiteDimensional⟩
def side (i : Fin 4) : Set Ambient := eD7 i '' rectangle
def carrier : Set Ambient :=
  sphere (0 : Plane) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
noncomputable def gWI (i : Fin 4) : AffineSubspace ℝ Ambient :=
  AffineSubspace.map (eD7 i).toAffineMap ⊤
theorem rgg (i : Fin 4) :
    Module.finrank ℝ (gWI i).direction ≤ 2 := by
  rw [gWI, AffineSubspace.map_direction, AffineSubspace.direction_top]
  exact (Submodule.finrank_map_le _ _).trans (by simp [Module.finrank_prod])
theorem rgf (i : Fin 4) : side i ⊆ gWI i := by
  rintro _ ⟨x, _, rfl⟩
  exact AffineSubspace.mem_map.mpr ⟨x, by trivial, rfl⟩
theorem rge (i : Fin 4) : Convex ℝ (side i) :=
  ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 / 2 : ℝ) (1 / 2))).affine_image
    (eD7 i).toAffineMap
theorem side_nonempty (i : Fin 4) : (side i).Nonempty := by
  exact ⟨eD7 i (0, 0), mem_image_of_mem _ (by norm_num [rectangle])⟩
theorem dZU (i : Fin 4) (z : Ambient) : z ∈ side i ↔
    z.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧
      ![z.1 1 = -1 ∧ z.1 0 ∈ Icc (-1) 1,
        z.1 0 = 1 ∧ z.1 1 ∈ Icc (-1) 1,
        z.1 1 = 1 ∧ z.1 0 ∈ Icc (-1) 1,
        z.1 0 = -1 ∧ z.1 1 ∈ Icc (-1) 1] i := by
  fin_cases i <;> constructor
  all_goals try
    (rintro ⟨p, hp, rfl⟩
     exact ⟨hp.2, rfl, hp.1⟩)
  all_goals
    rintro ⟨ht, hx, hy⟩
  · refine ⟨(z.1 0, z.2), ⟨hy, ht⟩, ?_⟩
    apply Prod.ext
    · ext j
      fin_cases j <;> simp [eD7, hx]
    · rfl
  · refine ⟨(z.1 1, z.2), ⟨hy, ht⟩, ?_⟩
    apply Prod.ext
    · ext j
      fin_cases j <;> simp [eD7, hx]
    · rfl
  · refine ⟨(z.1 0, z.2), ⟨hy, ht⟩, ?_⟩
    apply Prod.ext
    · ext j
      fin_cases j <;> simp [eD7, hx]
    · rfl
  · refine ⟨(z.1 1, z.2), ⟨hy, ht⟩, ?_⟩
    apply Prod.ext
    · ext j
      fin_cases j <;> simp [eD7, hx]
    · rfl
theorem iXQ : (⋃ i, side i) = carrier := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨ht, hi⟩ := (dZU i z).mp hi
    refine ⟨mem_sphere_zero_iff_norm.mpr (le_antisymm ?_ ?_), ht⟩
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      fin_cases i <;> fin_cases j <;>
        norm_num [Real.norm_eq_abs, abs_le] at hi ⊢ <;> aesop
    · fin_cases i
      · simpa [hi.1] using norm_le_pi_norm z.1 1
      · simpa [hi.1] using norm_le_pi_norm z.1 0
      · simpa [hi.1] using norm_le_pi_norm z.1 1
      · simpa [hi.1] using norm_le_pi_norm z.1 0
  · rintro ⟨hq, ht⟩
    have hn := mem_sphere_zero_iff_norm.mp hq
    have hbound (j : Fin 2) : z.1 j ∈ Icc (-1 : ℝ) 1 := by
      have h := norm_le_pi_norm z.1 j
      rw [hn, Real.norm_eq_abs, abs_le] at h
      exact h
    obtain ⟨j, hj⟩ := (IsGreatest.pi_norm z.1).1
    change ‖z.1 j‖ = ‖z.1‖ at hj
    rw [hn, Real.norm_eq_abs] at hj
    have heq : z.1 j = 1 ∨ z.1 j = -1 := (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hj
    fin_cases j <;> rcases heq with heq | heq
    · exact mem_iUnion.mpr ⟨1, (dZU 1 z).mpr ⟨ht, heq, hbound 1⟩⟩
    · exact mem_iUnion.mpr ⟨3, (dZU 3 z).mpr ⟨ht, heq, hbound 1⟩⟩
    · exact mem_iUnion.mpr ⟨2, (dZU 2 z).mpr ⟨ht, heq, hbound 0⟩⟩
    · exact mem_iUnion.mpr ⟨0, (dZU 0 z).mpr ⟨ht, heq, hbound 0⟩⟩
theorem iXR :
    (side 0 ∩ side 1).Nonempty ∧ (side 2 ∩ side 3).Nonempty ∧
      (side 0 ∩ side 3).Nonempty ∧ (side 1 ∩ side 2).Nonempty := by
  refine ⟨⟨(![1, -1], 0), ?_⟩, ⟨(![-1, 1], 0), ?_⟩,
    ⟨(![-1, -1], 0), ?_⟩, ⟨(![1, 1], 0), ?_⟩⟩ <;>
    norm_num [dZU] <;> trivial
theorem m2A : Disjoint (side 0) (side 2) ∧
    Disjoint (side 1) (side 3) := by
  constructor
  · apply disjoint_left.mpr
    intro z hz₀ hz₂
    have h₀ := (dZU 0 z).mp hz₀
    have h₂ := (dZU 2 z).mp hz₂
    have h : z.1 1 = -1 := h₀.2.1
    have h' : z.1 1 = 1 := h₂.2.1
    linarith
  · apply disjoint_left.mpr
    intro z hz₁ hz₃
    have h₁ := (dZU 1 z).mp hz₁
    have h₃ := (dZU 3 z).mp hz₃
    have h : z.1 0 = 1 := h₁.2.1
    have h' : z.1 0 = -1 := h₃.2.1
    linarith
theorem m2z (i : Fin 4) :
    ∃ C : SimplicialComplex ℝ Ambient, C.faces.Finite ∧ C.space = side i := by
  have afm := (aa2 (by norm_num : (-1 : ℝ) < 1)).prod
    (aa2 (by norm_num : (-1 / 2 : ℝ) < 1 / 2))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, abAP, _⟩, _⟩, _⟩ := afm
  have hmap := (J.wY (eD7 i)).afb hJ
  obtain ⟨C, hC, hCs⟩ := hmap.a9z
  exact ⟨C, hC, hCs.trans (congrArg (fun U => eD7 i '' U) abAP)⟩
theorem q67 (K : SimplicialComplex ℝ Ambient)
    (hK : K.space ⊆ carrier) : ∀ s ∈ K.faces, s.card ≤ 3 := by
  classical
  intro s hs
  apply K.cLB
    (Finset.univ.image gWI) (d := 2) ?_ ?_ hs
  · intro P hP
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    exact rgg i
  · intro x hx
    have hc : x ∈ ⋃ i, side i := iXQ.symm ▸ hK hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hc
    exact ⟨gWI i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      rgf i hi⟩
end PoincareMT.aY.c5x
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem rfX
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (C : Fin 4 → SimplicialComplex ℝ E) (hC : ∀ i, (C i).faces.Finite)
    (hcover : K.space = ⋃ i, (C i).space)
    (hconvex : ∀ i, Convex ℝ (C i).space) (hne : ∀ i, (C i).space.Nonempty)
    (P : Fin 4 → AffineSubspace ℝ E) (hCP : ∀ i, (C i).space ⊆ P i)
    (hdim : ∀ i, Module.finrank ℝ (P i).direction ≤ 2)
    (hadj : ((C 0).space ∩ (C 1).space).Nonempty ∧
      ((C 2).space ∩ (C 3).space).Nonempty ∧
      ((C 0).space ∩ (C 3).space).Nonempty ∧
      ((C 1).space ∩ (C 2).space).Nonempty)
    (hdisj : Disjoint (C 0).space (C 2).space ∧
      Disjoint (C 1).space (C 3).space) :
    K.aiu = 0 := by
  classical
  have hCK (i : Fin 4) : (C i).space ⊆ K.space := by
    rw [hcover]
    exact subset_iUnion (fun i => (C i).space) i
  have n8 (J : SimplicialComplex ℝ E) (hJ : J.space ⊆ K.space) :
      ∀ s ∈ J.faces, s.card ≤ 3 := by
    intro s hs
    apply J.cLB (Finset.univ.image P) (d := 2) ?_ ?_ hs
    · intro A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hdim i
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset (hJ hx))
      exact ⟨P i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hCP i hi⟩
  obtain ⟨R, L, hR, hRK, hL⟩ :=
    K.f6B hK C hC hCK
  have hLs (i : Fin 4) : (L i).space = (C i).space := (hL i).2
  have hLf (i : Fin 4) : (L i).faces.Finite := hR.subset (hL i).1
  have agh {A B : SimplicialComplex ℝ E}
      (hA : A ≤ R) (hB : B ≤ R) {s t : Finset E}
      (hs : s ∈ A.faces) (ht : t ∈ B.faces) :
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) :=
    R.inter_subset_convexHull (hA hs) (hB ht)
  let U₀₁ := (L 0).cEB (L 1) (fun _ hs _ ht =>
    agh (hL 0).1 (hL 1).1 hs ht)
  let U₂₃ := (L 2).cEB (L 3) (fun _ hs _ ht =>
    agh (hL 2).1 (hL 3).1 hs ht)
  let W := (L 0 ⊓ L 3).cEB (L 1 ⊓ L 2) (fun _ hs _ ht =>
    agh (le_trans inf_le_left (hL 0).1)
      (le_trans inf_le_left (hL 1).1) hs ht)
  have e4b : U₀₁.faces = (L 0).faces ∪ (L 1).faces := rfl
  have hU₂₃ : U₂₃.faces = (L 2).faces ∪ (L 3).faces := rfl
  have hW : W.faces = (L 0 ⊓ L 3).faces ∪ (L 1 ⊓ L 2).faces := rfl
  have fug : R.space = ⋃ i ∈ (Finset.univ : Finset (Fin 4)), (L i).space := by
    simp only [hLs, Finset.mem_univ, iUnion_true]
    exact hRK.aaN.trans hcover
  have q7 : R.faces = U₀₁.faces ∪ U₂₃.faces := by
    rw [R.kmH L (fun i => (hL i).1) _ fug,
      e4b, hU₂₃]
    ext s
    simp [Fin.exists_fin_succ, or_assoc]
  have hcount (i : Fin 4) : (L i).aiu = 1 :=
    (L i).f7P (hLf i)
      (hLs i ▸ hconvex i) (hLs i ▸ hne i) (P i) (hLs i ▸ hCP i) (hdim i)
  have hinter (i j : Fin 4) (hn : ((C i).space ∩ (C j).space).Nonempty) :
      (L i ⊓ L j).aiu = 1 := by
    have hs : (L i ⊓ L j).space = (C i).space ∩ (C j).space := by
      rw [c4R R (L i) (L j) (hL i).1 (hL j).1, hLs, hLs]
    apply (L i ⊓ L j).f7P
      ((hLf i).subset inf_le_left) (hs ▸ (hconvex i).inter (hconvex j))
      (hs ▸ hn) (P i) ?_ (hdim i)
    rw [hs]
    exact inter_subset_left.trans (hCP i)
  have hempty (i j : Fin 4) (hd : Disjoint (C i).space (C j).space) :
      (L i ⊓ L j).faces = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨x, hx⟩ := (L i ⊓ L j).nonempty_of_mem_faces hs
    have hi := (L i).convexHull_subset_space hs.1 (subset_convexHull ℝ _ hx)
    have hj := (L j).convexHull_subset_space hs.2 (subset_convexHull ℝ _ hx)
    exact disjoint_left.mp hd ((hLs i).subset hi) ((hLs j).subset hj)
  have h₀₂ := hempty 0 2 hdisj.1
  have h₁₃ := hempty 1 3 hdisj.2
  have abzW : ((L 0 ⊓ L 3) ⊓ (L 1 ⊓ L 2)).faces = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have rfY : s ∈ (L 0 ⊓ L 2).faces := ⟨hs.1.1, hs.2.2⟩
    rw [h₀₂] at rfY
    exact rfY
  have gOQ : R.aiu = 0 :=
    rfZ R (L 0) (L 1) (L 2) (L 3)
      U₀₁ U₂₃ W (hLf 0) (hLf 1) (hLf 2) (hLf 3) e4b hU₂₃ q7 hW
      (hcount 0) (hcount 1) (hcount 2) (hcount 3)
      (hinter 0 1 hadj.1) (hinter 2 3 hadj.2.1)
      (hinter 0 3 hadj.2.2.1) (hinter 1 2 hadj.2.2.2) h₀₂ h₁₃ abzW
  exact (K.gS9 R hK hR (n8 K subset_rfl)
    (n8 R hRK.aaN.subset) hRK.aaN.symm).trans gOQ
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.q7j (step : Step s t)
    {Z : Type*} {A : Set Z} {j : Z → t.Carrier} (hj : InjOn j A)
    {x y z : Z} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z)
    (hpy : step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j y)))
    (hpz : step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j z))) :
    y = z := by
  have hne : j x ≠ j y := fun h ↦ hxy (hj hx hy h)
  have hsub : ({j x, j y} : Set t.Carrier) ⊆
      (step.projection ∘ step.inclusion) ⁻¹' {step.projection (step.inclusion (j x))} := by
    intro a ha
    rcases mem_insert_iff.mp ha with rfl | ha
    · rfl
    · rw [mem_singleton_iff] at ha
      subst a
      exact hpy.symm
  have hpair := eq_of_subset_of_ncard_le hsub
    (by rw [ncard_pair hne]; exact (step.cc7 _).2)
    (step.cc7 _).1
  have efo : j z ∈ ({j x, j y} : Set t.Carrier) := hpair.symm.subset hpz.symm
  rcases mem_insert_iff.mp efo with hzx | hzy
  · exact False.elim (hxz (hj hx hz hzx.symm))
  · exact hj hy hz (mem_singleton_iff.mp hzy).symm
theorem Step.kj3 (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space ↦ j x)) :
    let p := (step.projection ∘ step.inclusion) ∘ j
    e5 s.charts p K.space ∧
      IsLocallyInjective (fun x : K.space ↦ p x) ∧
      ∃ (L : SimplicialComplex ℝ (V × V)) (D : SimplicialComplex ℝ V),
        L.faces.Finite ∧ D.faces.Finite ∧
        L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
          p z.1 = p z.2 ∧ z.1 ≠ z.2} ∧
        D.space = Prod.fst '' L.space ∧ D.space = aac p K.space ∧
        IsCompact D.space ∧ D.space ⊆ K.space := by
  dsimp only
  let p := (step.projection ∘ step.inclusion) ∘ j
  have hp : e5 s.charts p K.space :=
    hj.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ ↦ congrFun (step.ci8 k) x)
  have hlocal : IsLocallyInjective (fun x : K.space ↦ p x) :=
    step.dt3.isLocallyInjective.comp_right hji.continuous hji.injective
  obtain ⟨L, hL, hLs⟩ := hp.mVn s.compatible K hK hlocal
  obtain ⟨D, hD, hDs, _⟩ := (L.wY
    (ContinuousLinearMap.fst ℝ V V).toContinuousAffineMap).a9z hL
  have aEM : D.space = aac p K.space := by
    rw [hDs, hLs]
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab, hne⟩, rfl⟩
      exact ⟨ha, b, hb, hab, hne⟩
    · rintro ⟨hx, y, hy, hxy, hne⟩
      exact ⟨(x, y), ⟨hx, hy, hxy, hne⟩, rfl⟩
  refine ⟨hp, hlocal, L, D, hL, hD, hLs, hDs, aEM,
    D.adC hD, ?_⟩
  intro x hx
  exact (aEM.subset hx).1
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
structure arZ {E X ι : Type*} [Qd E] [Qd X]
    (e : ι → Qb X V3) (f : E → X)
    (S : Set E) (R : Set X) (x y : E) where
  chart : Qb X V3
  left : Set E
  right : Set E
  b7Z : left ⊆ S
  b70 : right ⊆ S
  bEg : IsOpen ((Subtype.val : S → E) ⁻¹' left)
  bEh : IsOpen ((Subtype.val : S → E) ⁻¹' right)
  disjoint : Disjoint left right
  labels : (x ∈ left ∧ y ∈ right) ∨ (x ∈ right ∧ y ∈ left)
  point : f x ∈ chart.source
  brY : IsEmbedding (fun z : left ↦ f z)
  brZ : IsEmbedding (fun z : right ↦ f z)
  aS1 : S ∩ f ⁻¹' chart.source = left ∪ right
  compatible : ∀ k, (e k).symm.trans chart ∈ jz V3
  blR : ∀ z ∈ chart.source, z ∈ f '' left ↔ chart z 0 = 0 ∧ z ∈ R
  blS : ∀ z ∈ chart.source, z ∈ f '' right ↔ chart z 1 = 0 ∧ z ∈ R
  region : chart.source ⊆ interior R ∨
    ((∀ z ∈ chart.source, z ∈ R ↔ 0 ≤ chart z 2) ∧
      ∀ z ∈ chart.source, z ∈ frontier R ↔ chart z 2 = 0)
theorem q5q
    {E X Y ι : Type*} [Qd E] [Qd X] [Qd Y]
    {e : ι → Qb X V3} {S : Set E} (d : E → Y) (p : Y → X)
    (hd : IsEmbedding (fun z : S ↦ d z))
    {R : Set X} {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : p (d x) = p (d y)) (w : a3z p)
    (T : Qb X V3)
    (ae0 : (d x ∈ w.left.source ∧ d y ∈ w.right.source) ∨
      (d x ∈ w.right.source ∧ d y ∈ w.left.source))
    (hxT : p (d x) ∈ T.source) (hTw : T.source ⊆ w.target)
    (lV : ∀ k, (e k).symm.trans T ∈ jz V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' S ∩ w.left.source) ↔
      T z 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' S ∩ w.right.source) ↔
      T z 1 = 0 ∧ z ∈ R)
    (wD : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) :
    Nonempty (arZ e (p ∘ d) S R x y) := by
  let L : Set E := (S ∩ d ⁻¹' w.left.source) ∩ (p ∘ d) ⁻¹' T.source
  let U : Set E := (S ∩ d ⁻¹' w.right.source) ∩ (p ∘ d) ⁻¹' T.source
  have ajQ (B : Qb Y X) (hB : (B : Y → X) = p) :
      IsOpen ((Subtype.val : S → E) ⁻¹'
        ((S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source)) ∧
      IsEmbedding (fun z : ((S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source : Set E) ↦
        p (d z)) := by
    constructor
    · have heq : (Subtype.val : S → E) ⁻¹'
          ((S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source) =
          (fun z : S ↦ d z) ⁻¹' (B.source ∩ B ⁻¹' T.source) := by
        ext z
        simp only [mem_preimage, mem_inter_iff, z.property, true_and, Function.comp_apply, hB]
      rw [heq]
      exact (B.isOpen_inter_preimage T.open_source).preimage hd.continuous
    · let A : Set E := (S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source
      have hs : A ⊆ S := fun _ h ↦ h.1.1
      have hd' : IsEmbedding (fun z : A ↦ d z) := hd.comp (IsEmbedding.inclusion hs)
      have hdB : IsEmbedding (fun z : A ↦ (⟨d z, z.property.1.2⟩ : B.source)) :=
        hd'.codRestrict _ _
      have hem : IsEmbedding (fun z : A ↦ B (d z)) := B.isEmbedding_restrict.comp hdB
      simpa only [hB] using hem
  have hL := ajQ w.left w.aU2
  have hU := ajQ w.right w.arF
  have q5s : p (d y) ∈ T.source := hxy ▸ hxT
  refine ⟨⟨T, L, U, fun _ h ↦ h.1.1, fun _ h ↦ h.1.1,
    hL.1, hU.1, ?_, ?_, hxT, hL.2, hU.2, ?_, lV, ?_, ?_, wD⟩⟩
  · exact disjoint_left.mpr (fun z hzL hzU ↦
      disjoint_left.mp w.disjoint hzL.1.2 hzU.1.2)
  · rcases ae0 with ⟨hxL, hyU⟩ | ⟨hxU, hyL⟩
    · exact Or.inl ⟨⟨⟨hx, hxL⟩, hxT⟩, ⟨⟨hy, hyU⟩, q5s⟩⟩
    · exact Or.inr ⟨⟨⟨hx, hxU⟩, hxT⟩, ⟨⟨hy, hyL⟩, q5s⟩⟩
  · ext z
    constructor
    · rintro ⟨hz, hzT⟩
      rcases w.aS1.subset (hTw hzT) with hzL | hzU
      · exact Or.inl ⟨⟨hz, hzL⟩, hzT⟩
      · exact Or.inr ⟨⟨hz, hzU⟩, hzT⟩
    · rintro (hz | hz) <;> exact ⟨hz.1.1, hz.2⟩
  · intro z hz
    rw [← hleft z hz]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨d a, ⟨⟨a, ha.1.1, rfl⟩, ha.1.2⟩, rfl⟩
    · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haL⟩, rfl⟩
      exact ⟨a, ⟨⟨ha, haL⟩, hz⟩, rfl⟩
  · intro z hz
    rw [← hright z hz]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨d a, ⟨⟨a, ha.1.1, rfl⟩, ha.1.2⟩, rfl⟩
    · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haU⟩, rfl⟩
      exact ⟨a, ⟨⟨ha, haU⟩, hz⟩, rfl⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe v w z a b
open Set Metric Topology Geometry
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable {E : Type v} {M : Type w} {ι : Type z}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → M} {r : M → ℝ} {C : Set M}
theorem abak
    {G : Type b} [Qa G] [Qc ℝ G]
    (q : M → G) (hq : InjOn q C) (hF : fF (q ∘ f) S.space)
    (hS : S.faces.Finite) (hsource : S.space = afx.source)
    (v0 : S.space) (hr : Qj r)
    (aYp : ∀ i, k7 (r ∘ (e i).symm) (e i).target)
    (s0 : Stage e S f r C) :
    ∃ t : Stage e S f r C, Reaches s0 t ∧
      ∀ (Y : Type a) [Qd Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → t.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ negative : C(Q2, Y),
            (∀ u : Q2,
              p (negative u) = t.af8 (afx.endpoint false, u)) → False := by
  classical
  obtain ⟨T, _, hcount⟩ :=
    hF.q0y ⟨v0, v0.property⟩
  let m : Stage e S f r C → ℕ := fun s ↦ T.ncard - (s.source '' T).ncard
  have aRe {s t : Stage e S f r C} (step : Step s t) : m t < m s := by
    let H : (ContinuousMap.id s.Carrier).HomotopyRel s.endpoint (range s.source) :=
      { s.deformation.toHomotopy with
        prop' := fun tau x hx ↦ s.deformation.eq_fst tau (s.eBG.subset hx) }
    have j6 (x : s.Carrier) : s.endpoint x ∈ range s.source := by
      rw [s.eBG, ← s.ci6]
      exact mem_range_self x
    have h := hcount s.Carrier (q ∘ s.projection) (s.q0z q hq)
      step.Cover step.projection step.covering step.two t.Carrier
      step.inclusion step.cTR.injective s.source
      (fun x ↦ congrArg q (s.source_eq x x.property)) t.source
      (fun x ↦ step.source_eq x x.property) s.endpoint H j6
    exact h.2.2.2
  let A : Set (Stage e S f r C) := {t | Reaches s0 t}
  have hA : A.Nonempty := ⟨s0, Relation.ReflTransGen.refl⟩
  let t := Function.argminOn m A hA
  have ht : t ∈ A := Function.argminOn_mem m A hA
  refine ⟨t, ht, ?_⟩
  intro Y instTop idz mOW p hp htwo negative abH
  obtain ⟨n, ⟨step⟩⟩ :=
    abal t hS hsource v0 hr aYp hp htwo negative abH
  have hn : n ∈ A := ht.tail ⟨step⟩
  exact Function.not_lt_argminOn m A hn (aRe step)
theorem q4I [T2Space M] [LocallyCompactSpace M]
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hf : e5 e f afx.source)
    {R : Set M} (hfR : MapsTo f afx.source R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ S : SimplicialComplex ℝ (V1 × V2),
      S.faces.Finite ∧ S.space = afx.source ∧
      ∃ (r : M → ℝ) (W : Set M) (s : Finset (f '' S.space))
        (q : M → (s → ℝ × E)) (C : Set M) (s0 t : Stage e S f r C),
        IsOpen W ∧ Ql C ∧ f '' S.space ⊆ interior C ∧ C ⊆ W ∧
        Qj r ∧
        (∀ i, k7 (r ∘ (e i).symm) (e i).target) ∧
        Qj q ∧
        (∀ i, k7 (q ∘ (e i).symm) (e i).target) ∧
        InjOn q C ∧ fF (q ∘ f) S.space ∧
        IsOpenEmbedding s0.projection ∧ Reaches s0 t ∧
        (∀ (Y : Type a) [Qd Y] [T2Space Y] [ConnectedSpace Y]
          (p : Y → t.Carrier), IsCoveringMap p →
            (∀ x, (p ⁻¹' {x}).ncard = 2) →
            ∀ negative : C(Q2, Y),
              (∀ u : Q2,
                p (negative u) = t.af8 (afx.endpoint false, u)) → False) ∧
        ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
          (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  obtain ⟨S, hS, hsource⟩ := afx.dIE
  let : PathConnectedSpace afx.source := q4N
  let : PathConnectedSpace S.space :=
    (Homeomorph.setCongr hsource).symm.surjective.pathConnectedSpace
      (Homeomorph.setCongr hsource).symm.continuous
  let v0 : S.space := ⟨(afx.endpoint false, ajf),
    hsource.symm ▸ ⟨sphere_subset_closedBall (afx.aOb false),
      ajf.property⟩⟩
  obtain ⟨r, W, s, q, C, s0, hW, hC, hAC, hCW, hr, aYp, hq, akv,
    bMZ, hF, hs0, j8⟩ :=
    q0A e lV hcover S hS (hsource.symm ▸ hf) v0
      (hsource.symm ▸ hfR) fq
  obtain ⟨t, hreach, hterm⟩ :=
    abak q bMZ hF hS hsource v0 hr aYp s0
  exact ⟨S, hS, hsource, r, W, s, q, C, s0, t, hW, hC, hAC, hCW, hr, aYp,
    hq, akv, bMZ, hF, hs0, hreach, hterm, j8⟩
end Geometry.aaU
end
section
open Set
namespace wZ
theorem dYt {L d : ℝ} (oT : 2 * d < L) :
    interior (m9 L d) = depth L ⁻¹' Ioo (-d) d := by
  rw [m9, sdiff_eq, interior_inter, interior_prod_eq,
    interior_Icc, interior_compl, closure_prod_eq,
    closure_Ioo (by linarith : d ≠ L - d)]
  ext p
  simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_compl_iff, mem_Icc,
    mem_preimage, depth, lt_min_iff]
  constructor
  · rintro ⟨⟨hx, hy⟩, hn⟩
    refine ⟨⟨⟨hx.1, hy.1⟩, ⟨by linarith [hx.2], by linarith [hy.2]⟩⟩, ?_⟩
    by_contra h
    have h' := le_min_iff.mp (le_of_not_gt h)
    have hxy := le_min_iff.mp h'.1
    have hxy' := le_min_iff.mp h'.2
    exact hn ⟨⟨hxy.1, by linarith [hxy'.1]⟩, ⟨hxy.2, by linarith [hxy'.2]⟩⟩
  · rintro ⟨⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩, h⟩
    refine ⟨⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩, ?_⟩
    rintro ⟨⟨ha, hb⟩, ⟨hc, he⟩⟩
    have hl : d ≤ min (min p.1 p.2) (min (L - p.1) (L - p.2)) :=
      le_min (le_min ha hc) (le_min (by linarith) (by linarith))
    exact (not_lt_of_ge hl) h
theorem dhg {L d : ℝ} (hd : 0 < d)
    (oT : 2 * d < L) {p : ℝ × ℝ} (hp : p ∈ m9 L d) :
    p ∈ frontier (m9 L d) ↔ |depth L p| = d := by
  have hclosed : IsClosed (m9 L d) :=
    (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
  rw [frontier, hclosed.closure_eq, mem_sdiff, and_iff_right hp,
    dYt oT]
  have hbounds := arO.mp hp
  simp only [mem_preimage, mem_Ioo]
  constructor
  · intro h
    rcases lt_or_eq_of_le hbounds.1 with hlo | he
    · rcases lt_or_eq_of_le hbounds.2 with hhi | he
      · exact (h ⟨hlo, hhi⟩).elim
      · rw [he, abs_of_pos hd]
    · rw [← he, abs_neg, abs_of_pos hd]
  · intro he h
    have hlt : |depth L p| < d := abs_lt.mpr h
    linarith
end wZ
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
structure gUi {S T : Set P2} (D : dYY S T) where
  chart : (j : Fin 2) → Sq ≃ₜ D.disk j
  bno : ∀ j, (chart j).f8
  aa7S : ∀ t : I,
    (chart 0 ⟨(0, t), by norm_num, t.property⟩ : P2) =
      chart 1 ⟨(0, t), by norm_num, t.property⟩
  aa7T : ∀ t : I,
    (chart 0 ⟨(1, t), by norm_num, t.property⟩ : P2) =
      chart 1 ⟨(1, t), by norm_num, t.property⟩
  mSB : ∀ j (z : Sq), (chart j z : P2) ∈ D.outer j ↔ (z : P2).2 = 0
  mSC : ∀ j (z : Sq), (chart j z : P2) ∈ D.inner j ↔ (z : P2).2 = 1
  q3j : ∀ j (z : Sq), (chart j z : P2) ∈ D.left ↔ (z : P2).1 = 0
  q3k : ∀ j (z : Sq), (chart j z : P2) ∈ D.right ↔ (z : P2).1 = 1
theorem dYY.mSD {S T : Set P2}
    (D : dYY S T) : Nonempty (gUi D) := by
  obtain ⟨l, hl, hl0, hl1⟩ := D.duc.aDH D.mSu
  obtain ⟨r, hr, hr0, hr1⟩ := D.dud.aDH D.mSv
  have hex (j : Fin 2) : ∃ H : Sq ≃ₜ D.disk j, H.f8 ∧
      (∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) = l t) ∧
      (∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) = r t) ∧
      (∀ z : Sq, (H z : P2) ∈ D.outer j ↔ (z : P2).2 = 0) ∧
      (∀ z : Sq, (H z : P2) ∈ D.inner j ↔ (z : P2).2 = 1) ∧
      (∀ z : Sq, (H z : P2) ∈ D.left ↔ (z : P2).1 = 0) ∧
      (∀ z : Sq, (H z : P2) ∈ D.right ↔ (z : P2).1 = 1) := by
    obtain ⟨p, hp, hp0, hp1⟩ := (D.bTI j).aDH D.xy_ne
    obtain ⟨q, hq, hq0, hq1⟩ := (D.eaQ j).aDH D.mSt
    obtain ⟨H, hH, hHp, hHq, hHl, hHr⟩ := mSE
      (D.cV1 j) p q l r hp hq hl hr hp0 hp1 hq0 hq1 hl0 hl1 hr0 hr1
      (D.mSw j) D.eg3 (D.kix j) (D.kiy j)
      (D.kiz j) (D.kiA j)
    exact ⟨H, hH, hHl, hHr,
      kiB H p (by norm_num) hHp,
      kiB H q (by norm_num) hHq,
      q3l H l (by norm_num) hHl,
      q3l H r (by norm_num) hHr⟩
  choose H hH hHl hHr hp hq hl' hr' using hex
  exact ⟨⟨H, hH, fun t ↦ (hHl 0 t).trans (hHl 1 t).symm,
    fun t ↦ (hHr 0 t).trans (hHr 1 t).symm, hp, hq, hl', hr'⟩⟩
namespace dYY
variable {S T : Set P2} (D : dYY S T)
theorem mSF (j : Fin 2) : D.outer j ⊆ D.disk j :=
  fun _ hz ↦ (D.cV1 j).1 (Or.inl (Or.inl hz))
theorem mSG (j : Fin 2) : D.inner j ⊆ D.disk j :=
  fun _ hz ↦ (D.cV1 j).1 (Or.inl (Or.inr hz))
theorem aa7U (j : Fin 2) : D.left ⊆ D.disk j :=
  fun _ hz ↦ (D.cV1 j).1 (Or.inr (Or.inl hz))
theorem aa7V (j : Fin 2) : D.right ⊆ D.disk j :=
  fun _ hz ↦ (D.cV1 j).1 (Or.inr (Or.inr hz))
theorem iSb (j : Fin 2) (z : D.disk j) :
    (z : P2) ∈ frontier T ↔ (z : P2) ∈ D.outer j := by
  have hcase : ∀ k : Fin 2, ∀ w ∈ D.outer k, w ∈ D.left ∪ D.right → w ∈ D.outer j := by
    intro k w hw kH
    rcases kH with hl | hr
    · have hh : w = D.x := (D.kix k).subset ⟨hw, hl⟩
      exact hh ▸ (D.bTI j).1 (Or.inl rfl)
    · have hh : w = D.y := (D.kiy k).subset ⟨hw, hr⟩
      exact hh ▸ (D.bTI j).1 (Or.inr rfl)
  constructor
  · intro hz
    rcases D.kiu.symm.subset hz with hz | hz
    · fin_cases j
      · exact hz
      · exact hcase 0 _ hz (D.ehK.subset ⟨D.mSF 0 hz, z.property⟩)
    · fin_cases j
      · exact hcase 1 _ hz (D.ehK.subset ⟨z.property, D.mSF 1 hz⟩)
      · exact hz
  · intro hz
    apply D.kiu.subset
    fin_cases j
    · exact Or.inl hz
    · exact Or.inr hz
theorem iSc (j : Fin 2) (z : D.disk j) :
    (z : P2) ∈ frontier S ↔ (z : P2) ∈ D.inner j := by
  have hcase : ∀ k : Fin 2, ∀ w ∈ D.inner k, w ∈ D.left ∪ D.right → w ∈ D.inner j := by
    intro k w hw kH
    rcases kH with hl | hr
    · have hh : w = D.a := (D.kiz k).subset ⟨hw, hl⟩
      exact hh ▸ (D.eaQ j).1 (Or.inl rfl)
    · have hh : w = D.b := (D.kiA k).subset ⟨hw, hr⟩
      exact hh ▸ (D.eaQ j).1 (Or.inr rfl)
  constructor
  · intro hz
    rcases D.kiw.symm.subset hz with hz | hz
    · fin_cases j
      · exact hz
      · exact hcase 0 _ hz (D.ehK.subset ⟨D.mSG 0 hz, z.property⟩)
    · fin_cases j
      · exact hcase 1 _ hz (D.ehK.subset ⟨z.property, D.mSG 1 hz⟩)
      · exact hz
  · intro hz
    apply D.kiw.subset
    fin_cases j
    · exact Or.inl hz
    · exact Or.inr hz
end dYY
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
theorem aa8k
    (A L : SimplicialComplex ℝ E) [Fintype A.faces]
    (hLA : L ≤ A)
    (hbound : ∀ t ∈ A.faces, t.card ≤ 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 2)
    {p : E} (s : Bool → Finset E) (hs : ∀ j, s j ∈ L.faces)
    (hsc : ∀ j, (s j).card = 2) (hps : ∀ j, p ∈ s j)
    (hsne : s false ≠ s true)
    (arc : Bool → Set E)
    (aPM : ∀ b, c8 ℝ (arc b)
      {(s false).centroid ℝ id, (s true).centroid ℝ id})
    (aa8x : arc false ∪ arc true = (A.aaB.link p).space)
    (kiM : arc false ∩ arc true = {(s false).centroid ℝ id, (s true).centroid ℝ id}) :
    ∃ t : Bool → Bool → Finset E,
      (∀ j b, t j b ∈ A.faces ∧ (t j b).card = 3 ∧ s j ⊆ t j b) ∧
      (∀ j, t j false ≠ t j true) ∧
      (∀ j u, u ∈ A.faces → u.card = 3 → s j ⊆ u →
        u = t j false ∨ u = t j true) ∧
      (∀ j b, (s j).centroid ℝ id ≠ (t j b).centroid ℝ id) ∧
      (∀ j b, c8 ℝ
        (segment ℝ ((s j).centroid ℝ id) ((t j b).centroid ℝ id))
        {(s j).centroid ℝ id, (t j b).centroid ℝ id}) ∧
      (∀ j b, segment ℝ ((s j).centroid ℝ id) ((t j b).centroid ℝ id) ⊆ arc b) ∧
      (∀ j, (A.m6 (s j)).space =
        segment ℝ ((s j).centroid ℝ id) ((t j false).centroid ℝ id) ∪
          segment ℝ ((s j).centroid ℝ id) ((t j true).centroid ℝ id)) ∧
      ∀ j, segment ℝ ((s j).centroid ℝ id) ((t j false).centroid ℝ id) ∩
        segment ℝ ((s j).centroid ℝ id) ((t j true).centroid ℝ id) =
          {(s j).centroid ℝ id} := by
  classical
  have z4 (j : Bool) := mSU A hbound k9 (hLA (hs j)) (hsc j)
  choose t ht htn eDa hI hne hd hU aDG using z4
  let c := fun j => (s j).centroid ℝ id
  let d := fun j b => segment ℝ (c j) ((t j b).centroid ℝ id)
  have hdis := q3y A L kL aIs
    (hs false) (hs true) (hsc false) (hsc true) hsne
  have hcenter (j : Bool) : c j ∈ (A.m6 (s j)).space :=
    (A.m6 (s j)).vertices_subset_space
      (A.blJ (hLA (hs j)))
  have hcn : c false ≠ c true := fun h =>
    disjoint_left.mp hdis (hcenter false) (h.symm ▸ hcenter true)
  have hdJ (j b : Bool) : d j b ⊆ (A.m6 (s j)).space := by
    rw [hU j]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  have hdW (j b : Bool) : d j b ⊆ ⋃ b, arc b := by
    intro x hx
    have hxW := aa8s A (hLA (hs j)) (hsc j) (hps j)
      (hdJ j b hx)
    rw [← aa8x] at hxW
    rcases hxW with hxW | hxW
    · exact mem_iUnion.mpr ⟨false, hxW⟩
    · exact mem_iUnion.mpr ⟨true, hxW⟩
  have aso (j b : Bool) : c (!j) ∉ d j b := by
    intro h
    cases j
    · exact disjoint_left.mp hdis (hdJ false b h) (hcenter true)
    · exact disjoint_left.mp hdis (hcenter false) (hdJ true b h)
  have ae0 (j : Bool) : ∃ i : Bool, d j false ⊆ arc i ∧ d j true ⊆ arc (!i) := by
    have hAj (b : Bool) : c8 ℝ (arc b) {c j, c (!j)} := by
      cases j
      · exact aPM b
      · simpa only [c, Bool.not_true, pair_comm] using aPM b
    have hIj : Pairwise (fun b e => arc b ∩ arc e = {c j, c (!j)}) := by
      intro b e hbe
      cases b <;> cases e
      · exact (hbe rfl).elim
      · cases j
        · exact kiM
        · simpa only [c, Bool.not_true, pair_comm] using kiM
      · cases j
        · simpa only [c, Bool.not_false, inter_comm] using kiM
        · simpa only [c, Bool.not_true, pair_comm, inter_comm] using kiM
      · exact (hbe rfl).elim
    exact q3E arc (d j) (fun b => (t j b).centroid ℝ id)
      hAj (by cases j; exact hcn; exact hcn.symm) hIj (hd j)
      (fun b => (hne j b).symm) (hdW j) (aso j) (aDG j)
  choose label hl using ae0
  let t' : Bool → Bool → Finset E := fun j b => t j (Bool.xor (label j) b)
  have hsub (j b : Bool) : segment ℝ (c j) ((t' j b).centroid ℝ id) ⊆ arc b := by
    rcases hl j with ⟨h₀, h₁⟩
    cases agN : label j <;> cases b <;> simp only [agN, Bool.not_false,
      Bool.not_true] at h₀ h₁ <;> simp only [t', agN, Bool.xor_false,
      Bool.xor_true, Bool.not_true, Bool.not_false] <;> assumption
  refine ⟨t', (fun j b => ht j _), ?_, ?_, (fun j b => hne j _),
    (fun j b => hd j _), hsub, ?_, ?_⟩
  · intro j
    cases agN : label j
    · simpa only [t', agN, Bool.false_xor] using htn j
    · simpa only [t', agN, Bool.true_xor, Bool.not_false, Bool.not_true] using (htn j).symm
  · intro j u hu huc hsu
    have h := eDa j u hu huc hsu
    cases agN : label j
    · simpa only [t', agN, Bool.false_xor] using h
    · simpa only [t', agN, Bool.true_xor, Bool.not_false, Bool.not_true] using h.symm
  · intro j
    cases agN : label j
    · simpa only [t', agN, Bool.false_xor] using hU j
    · simpa only [t', agN, Bool.true_xor, Bool.not_false, Bool.not_true, union_comm] using hU j
  · intro j
    cases agN : label j
    · simpa only [t', agN, Bool.false_xor] using aDG j
    · simpa only [t', agN, Bool.true_xor, Bool.not_false, Bool.not_true, inter_comm] using aDG j
end PoincareMT.aY.dO
end
section
open Set wZ
namespace PoincareMT.aY.dO
theorem aa8n
    {E : Type*} [Qd E] {B T S U : Set E} {L d : ℝ}
    (hd : 0 < d) (c : m9 L d ≃ₜ T)
    (hTB : T ⊆ B) (hST : S ⊆ T)
    (lP : ∀ p : m9 L d, (c p : E) ∈ S ↔ depth L p = 0)
    (hU : IsOpen U) (hSU : S ⊆ U) (hUT : U ∩ B ⊆ T) :
    ∃ F O : Set E, IsOpen O ∧ F = B ∩ O ∧
      S ⊆ F ∧ F ⊆ T ∧ F ⊆ B ∧
      IsOpen ((Subtype.val : B → E) ⁻¹' F) ∧
      F = U ∩ ((fun p : m9 L d => (c p : E)) ''
        {p | depth L p ∈ Ioo (-d) d}) ∧
      ∀ x : T, (x : E) ∈ F → depth L (c.symm x) ∈ Ioo (-d) d := by
  let rE : Set (m9 L d) := {p | depth L p ∈ Ioo (-d) d}
  have sW : IsOpen rE := isOpen_Ioo.preimage
    ((f87 L).comp continuous_subtype_val)
  obtain ⟨O, hO, bnl⟩ := isOpen_induced_iff.mp (c.isOpenMap rE sW)
  let F := B ∩ (U ∩ O)
  have hFT : F ⊆ T := fun _ hx => hUT ⟨hx.2.1, hx.1⟩
  have hSF : S ⊆ F := by
    intro x hx
    let p := c.symm ⟨x, hST hx⟩
    have hcp : (c p : E) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have hp0 : depth L p = 0 := (lP p).mp (hcp.symm ▸ hx)
    have csP : p ∈ rE := by
      change depth L p ∈ Ioo (-d) d
      rw [hp0]
      exact ⟨neg_neg_of_pos hd, hd⟩
    have xQ : x ∈ O := bnl.symm.subset
      (show (⟨x, hST hx⟩ : T) ∈ c '' rE from ⟨p, csP, c.apply_symm_apply _⟩)
    exact ⟨hTB (hST hx), hSU hx, xQ⟩
  have hopen : IsOpen ((Subtype.val : B → E) ⁻¹' F) := by
    have heq : (Subtype.val : B → E) ⁻¹' F = (Subtype.val : B → E) ⁻¹' (U ∩ O) := by
      ext x
      simp only [mem_preimage, F, mem_inter_iff, x.property, true_and]
    rw [heq]
    exact (hU.inter hO).preimage continuous_subtype_val
  have yQ (x : T) (hx : (x : E) ∈ F) : depth L (c.symm x) ∈ Ioo (-d) d := by
    obtain ⟨p, hp, hpx⟩ := bnl.subset (show x ∈ (Subtype.val : T → E) ⁻¹' O from hx.2.2)
    rw [← hpx, c.symm_apply_apply]
    exact hp
  refine ⟨F, U ∩ O, hU.inter hO, rfl, hSF, hFT, inter_subset_left, hopen, ?_, yQ⟩
  ext x
  constructor
  · intro hx
    exact ⟨hx.2.1, c.symm ⟨x, hFT hx⟩, yQ ⟨x, hFT hx⟩ hx,
      congrArg Subtype.val (c.apply_symm_apply _)⟩
  · rintro ⟨hxU, p, hp, rfl⟩
    have xQ : (c p : E) ∈ O := bnl.symm.subset ⟨p, hp, rfl⟩
    exact ⟨hTB (c p).property, hxU, xQ⟩
end PoincareMT.aY.dO
end
section
open Set
namespace SimpleGraph
private noncomputable def aa6A {V : Type*} [Qe V]
    (G : SimpleGraph V) (S : Finset V) (p : (S : Set V)) :
    (G.induce (S : Set V)).induce ({p}ᶜ : Set (S : Set V)) ≃g
      G.induce (S.erase p.val : Set V) where
  toEquiv :=
    { toFun := fun q => ⟨q.val.val, Finset.mem_erase.mpr
        ⟨fun h => q.property (mem_singleton_iff.mpr (Subtype.ext h)), q.val.property⟩⟩
      invFun := fun q => ⟨⟨q.val, (Finset.mem_erase.mp q.property).2⟩, by
        intro h
        exact (Finset.mem_erase.mp q.property).1
          (congrArg Subtype.val (mem_singleton_iff.mp h))⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := by intros; rfl
end SimpleGraph
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem kh5
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (S : Finset K.vertices)
    (htree : (K.lJ.pZ.induce (S : Set K.vertices)).IsTree) :
    c8 (ℝ × ℝ) (K.aH1 (S : Set K.vertices))
      (K.bez (S : Set K.vertices)) := by
  classical
  revert htree
  refine S.strongInductionOn ?_
  intro A ih hA
  rcases subsingleton_or_nontrivial (A : Set K.vertices) with hsub | hnt
  · let : Subsingleton (A : Set K.vertices) := hsub
    obtain ⟨p⟩ := hA.connected.nonempty
    have hset : (A : Set K.vertices) = {p.val} := by
      ext v
      constructor
      · intro hv
        exact mem_singleton_iff.mpr
          (congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : (A : Set K.vertices)) p))
      · rintro rfl
        exact p.property
    rw [hset, K.iRY, K.mRZ]
    exact K.iQv hpure k9
      p.val.property (abz p.val.val p.val.property)
  · let : Nontrivial (A : Set K.vertices) := hnt
    obtain ⟨p, hp⟩ := hA.exists_vert_degree_one_of_nontrivial
    obtain ⟨q, hpq, hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hp
    have awd : (K.lJ.pZ.induce
        (A.erase p.val : Set K.vertices)).IsTree := by
      apply (SimpleGraph.aa6A K.lJ.pZ A p).isTree_iff.mp
      exact ⟨hA.connected.induce_compl_singleton_of_degree_eq_one hp,
        hA.isAcyclic.induce {p}ᶜ⟩
    have cQ := ih (A.erase p.val) (Finset.erase_ssubset p.property) awd
    have hq : q.val ∈ A.erase p.val := Finset.mem_erase.mpr
      ⟨fun h => hpq.ne (Subtype.ext h.symm), q.property⟩
    have u6 : ({p.val.val, q.val.val} : Finset E) ∈ K.faces := by
      have h := hpq.2
      change ({p.val, q.val} : Finset K.vertices).map (Function.Embedding.subtype _) ∈
        K.faces at h
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using h
    have aSm (r : K.vertices) (hr : r ∈ A.erase p.val)
        (hpr : ({p.val.val, r.val} : Finset E) ∈ K.faces) : r = q.val := by
      let rA : (A : Set K.vertices) := ⟨r, (Finset.mem_erase.mp hr).2⟩
      have hadj : (K.lJ.pZ.induce (A : Set K.vertices)).Adj p rA := by
        refine ⟨?_, ?_⟩
        · intro h
          have he : p.val = r := h
          exact (Finset.mem_erase.mp hr).1 he.symm
        · change ({p.val, r} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
          simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
            using hpr
      exact congrArg Subtype.val (hunique rA hadj)
    have hnew := K.aaZW hpure k9 abz
      (S := (A.erase p.val : Set K.vertices)) (Finset.notMem_erase p.val A)
      hq u6 aSm cQ
    have hset : insert p.val (A.erase p.val : Set K.vertices) = (A : Set K.vertices) := by
      rw [← Finset.coe_insert, Finset.insert_erase p.property]
    rwa [hset] at hnew
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
theorem aa6o
    {d : V2 → P2} (hd : fF d D)
    (hemb : Topology.IsEmbedding (fun x : D ↦ d x)) (him : d '' D = T) :
    ∃ H : D ≃ₜ T, H.f8 ∧ ∀ x : D, (H x : P2) = d x := by
  have hinj : InjOn d D := by
    intro x hx y hy heq
    exact congrArg Subtype.val
      (hemb.injective (show d (⟨x, hx⟩ : D) = d (⟨y, hy⟩ : D) from heq))
  obtain ⟨H, hH, hval⟩ := hd.akI hinj
  let H' := H.trans (Homeomorph.setCongr him)
  exact ⟨H', ⟨d, hd, hval⟩, hval⟩
theorem aa6p
    {E0 E1 X : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    {S0 W0 : Set E0} {S1 W1 : Set E1}
    (cVU : W0 ⊆ S0) (c5e : W1 ⊆ S1)
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (H : D ≃ₜ T)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, cVU (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, c5e (p1 t).property⟩ : P2) = p t)
    {f0 : E0 → X} {f1 : E1 → X} {f : P2 → X} {g : V2 → X}
    (hg : ∀ x : D, g x = f (H x))
    (hf0 : ∀ x : S0, f (n0 x) = f0 x) (hf1 : ∀ x : S1, f (n1 x) = f1 x) :
    let j0 := fun x : S0 ↦ (H.symm ⟨n0 x, Or.inl (n0 x).property⟩ : V2)
    let j1 := fun x : S1 ↦ (H.symm ⟨n1 x, Or.inr (n1 x).property⟩ : V2)
    Topology.IsEmbedding j0 ∧ Topology.IsEmbedding j1 ∧ range j0 ∪ range j1 = D ∧
    (∀ x : S0, g (j0 x) = f0 x) ∧ (∀ x : S1, g (j1 x) = f1 x) ∧
    (∀ (x : S0) (y : S1), j0 x = j1 y ↔
      ∃! t : I01, (x : E0) = p0 t ∧ (y : E1) = p1 t) ∧
    ∀ U : Set X, D ∩ g ⁻¹' U =
      j0 '' {x : S0 | f0 x ∈ U} ∪ j1 '' {x : S1 | f1 x ∈ U} := by
  let j0 := fun x : S0 ↦ (H.symm ⟨n0 x, Or.inl (n0 x).property⟩ : V2)
  let j1 := fun x : S1 ↦ (H.symm ⟨n1 x, Or.inr (n1 x).property⟩ : V2)
  have hj0 : Topology.IsEmbedding j0 := Topology.IsEmbedding.subtypeVal.comp
    (H.symm.isEmbedding.comp ((Topology.IsEmbedding.inclusion subset_union_left).comp n0.isEmbedding))
  have hj1 : Topology.IsEmbedding j1 := Topology.IsEmbedding.subtypeVal.comp
    (H.symm.isEmbedding.comp ((Topology.IsEmbedding.inclusion subset_union_right).comp n1.isEmbedding))
  have hcover : range j0 ∪ range j1 = D := by
    ext y
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact (H.symm _).property
    · intro hy
      rcases (H ⟨y, hy⟩).property with hR | hL
      · refine Or.inl ⟨n0.symm ⟨H ⟨y, hy⟩, hR⟩, ?_⟩
        dsimp only [j0]
        simp only [n0.apply_symm_apply]
        exact congrArg Subtype.val (H.symm_apply_apply ⟨y, hy⟩)
      · refine Or.inr ⟨n1.symm ⟨H ⟨y, hy⟩, hL⟩, ?_⟩
        dsimp only [j1]
        simp only [n1.apply_symm_apply]
        exact congrArg Subtype.val (H.symm_apply_apply ⟨y, hy⟩)
  have aYq (x : S0) : g (j0 x) = f0 x := by
    rw [hg (H.symm _), H.apply_symm_apply]
    exact hf0 x
  have aWN (x : S1) : g (j1 x) = f1 x := by
    rw [hg (H.symm _), H.apply_symm_apply]
    exact hf1 x
  refine ⟨hj0, hj1, hcover, aYq, aWN, ?_, ?_⟩
  · intro x y
    have heq : j0 x = j1 y ↔ (n0 x : P2) = n1 y := by
      constructor
      · intro hxy
        exact congrArg Subtype.val (H.symm.injective (Subtype.ext hxy))
      · intro hxy
        exact congrArg (fun z : T ↦ (H.symm z : V2)) (Subtype.ext hxy)
    rw [heq]
    constructor
    · exact mQL cVU c5e n0 n1 p0 p1 p h0 h1 x y
    · rintro ⟨t, ht, _⟩
      exact (e2s cVU c5e n0 n1 p0 p1 p h0 h1 x y).mpr
        ⟨t, ht⟩
  · intro U
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      rcases hcover.symm.subset hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨x, by simpa only [mem_preimage, mem_ofPred_eq, aYq] using hyU, rfl⟩
      · exact Or.inr ⟨x, by simpa only [mem_preimage, mem_ofPred_eq, aWN] using hyU, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(H.symm _).property, by
          change g (j0 x) ∈ U
          simpa only [aYq, mem_ofPred_eq] using hx⟩
      · exact ⟨(H.symm _).property, by
          change g (j1 x) ∈ U
          simpa only [aWN, mem_ofPred_eq] using hx⟩
def aBs {E : Type*} [Qd E] {S : Set E}
    (n : S ≃ₜ TR) (x : S) : T := ⟨n x, Or.inl (n x).property⟩
def a2i {E : Type*} [Qd E] {S : Set E}
    (n : S ≃ₜ TL) (x : S) : T := ⟨n x, Or.inr (n x).property⟩
theorem bh5 {E : Type*} [Qd E] {S : Set E}
    (n : S ≃ₜ TR) : Topology.IsEmbedding (aBs n) :=
  (Topology.IsEmbedding.inclusion subset_union_left).comp n.isEmbedding
theorem eCW {E : Type*} [Qd E] {S : Set E}
    (n : S ≃ₜ TL) : Topology.IsEmbedding (a2i n) :=
  (Topology.IsEmbedding.inclusion subset_union_right).comp n.isEmbedding
theorem eCX {E0 E1 : Type*} [Qd E0] [Qd E1]
    {S0 : Set E0} {S1 : Set E1} (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (z : T) :
    (∃ x, aBs n0 x = z) ∨ (∃ y, a2i n1 y = z) := by
  rcases z.property with hz | hz
  · exact Or.inl ⟨n0.symm ⟨z, hz⟩, Subtype.ext (congrArg (fun x : TR ↦ (x : P2))
      (n0.apply_symm_apply ⟨z, hz⟩))⟩
  · exact Or.inr ⟨n1.symm ⟨z, hz⟩, Subtype.ext (congrArg (fun x : TL ↦ (x : P2))
      (n1.apply_symm_apply ⟨z, hz⟩))⟩
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
theorem mQM
    {E F : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] {S W : Set E} {T : Set F} {a b : E}
    (H : S ≃ₜ T) (hH : H.f8)
    (hW : c8 ℝ W {a, b}) (hWS : W ⊆ S)
    (p : I01 ≃ₜ W) (hp : p.f8) :
    ∃ q : I01 ≃ₜ ((fun x : S ↦ (H x : F)) '' (Subtype.val ⁻¹' W)),
      q.f8 ∧ ∀ t : I01, (q t : F) = H ⟨p t, hWS (p t).property⟩ := by
  obtain ⟨f, hf, hval⟩ := hH
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfW : fF f W := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hWS)
  obtain ⟨j, hj, aOM⟩ := hfW.akI (hinj.mono hWS)
  have himage : f '' W = (fun x : S ↦ (H x : F)) '' (Subtype.val ⁻¹' W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWS hx⟩, hx, hval ⟨x, hWS hx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x).symm⟩
  let j' := j.trans (Homeomorph.setCongr himage)
  have hj' : j'.f8 := ⟨f, hfW, aOM⟩
  refine ⟨p.trans j', hp.trans hj', ?_⟩
  intro t
  exact (aOM (p t)).trans (hval ⟨p t, hWS (p t).property⟩).symm
theorem aa5p
    {E0 E1 : Type*} [Qd E0] [Qd E1]
    {S0 W0 B0 : Set E0} {S1 W1 B1 : Set E1}
    {a0 b0 : E0} {a1 b1 : E1}
    (cVU : W0 ⊆ S0) (c5e : W1 ⊆ S1)
    (c5j : B0 ⊆ S0) (c5k : B1 ⊆ S1)
    (dt7 : W0 ∩ B0 = {a0, b0}) (dIP : W1 ∩ B1 = {a1, b1})
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (bBu : (p0 (0 : unitInterval) : E0) = a0)
    (bvx : (p0 (1 : unitInterval) : E0) = b0)
    (bwh : (p1 (0 : unitInterval) : E1) = a1)
    (bGo : (p1 (1 : unitInterval) : E1) = b1)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, cVU (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, c5e (p1 t).property⟩ : P2) = p t) :
    ((fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)) ∩
      ((fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)) =
        {(p (0 : unitInterval) : P2), (p (1 : unitInterval) : P2)} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
    obtain ⟨t, hxt, _⟩ :=
      (e2s cVU c5e n0 n1 p0 p1 p h0 h1 x y).mp
        heq.symm
    have htB : (p0 t : E0) ∈ B0 := hxt ▸ hx
    have htend : (p0 t : E0) ∈ ({a0, b0} : Set E0) :=
      dt7.subset ⟨(p0 t).property, htB⟩
    have hx' : x = ⟨p0 t, cVU (p0 t).property⟩ := Subtype.ext hxt
    change (n0 x : P2) ∈ {(p (0 : unitInterval) : P2), (p (1 : unitInterval) : P2)}
    rw [hx', h0]
    rcases htend with ht | ht
    · have ht0 : t = 0 := p0.injective (Subtype.ext (ht.trans bBu.symm))
      simp [ht0]
    · have ht1 : t = 1 := p0.injective (Subtype.ext (ht.trans bvx.symm))
      simp [ht1]
  · have hmem (t : I01) (ht : t = 0 ∨ t = 1) :
        (p t : P2) ∈ ((fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)) ∩
          ((fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)) := by
      have hb0 : (p0 t : E0) ∈ B0 := by
        apply (dt7.symm.subset ?_).2
        rcases ht with rfl | rfl <;> simp [bBu, bvx]
      have hb1 : (p1 t : E1) ∈ B1 := by
        apply (dIP.symm.subset ?_).2
        rcases ht with rfl | rfl <;> simp [bwh, bGo]
      exact ⟨⟨⟨p0 t, c5j hb0⟩, hb0, h0 t⟩,
        ⟨⟨p1 t, c5k hb1⟩, hb1, h1 t⟩⟩
    intro hz
    rcases hz with hz | hz
    · simpa only [hz] using hmem 0 (Or.inl rfl)
    · simpa only [mem_singleton_iff.mp hz] using hmem 1 (Or.inr rfl)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
theorem q2k
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (c : P2 → E)
    (apZ : fF c source) (hci : InjOn c source)
    (hcS : MapsTo c source S)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1) :
    c8 ℝ (c '' arm 0) {c (0, 0), c (1, 0)} ∧
      c (0, 0) ∈ Q ∧ c (1, 0) ∈ Q ∧ c (0, 0) ≠ c (1, 0) ∧
      (c '' arm 0) \ {c (0, 0), c (1, 0)} ⊆ S \ Q := by
  have hcenter : arm 0 ⊆ source := by
    rintro x ⟨hx, hx0⟩
    exact ⟨hx, by simp only [mem_singleton_iff] at hx0; rw [hx0]; norm_num⟩
  have h0 : ((0, 0) : P2) ∈ source := by norm_num [source]
  have h1 : ((1, 0) : P2) ∈ source := by norm_num [source]
  have hball := (cVw 0).1.aqT apZ hcenter hci
  rw [image_pair] at hball
  refine ⟨hball, (hcQ _ h0).mpr (Or.inl rfl), (hcQ _ h1).mpr (Or.inr rfl), ?_, ?_⟩
  · intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst (hci h0 h1 h)
    norm_num at h01
  · rintro y ⟨⟨x, hx, rfl⟩, hnot⟩
    refine ⟨hcS (hcenter hx), ?_⟩
    intro hxQ
    have hx0 : x.2 = 0 := hx.2
    rcases (hcQ x (hcenter hx)).mp hxQ with hleft | hright
    · have heq : x = (0, 0) := Prod.ext hleft hx0
      exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, true_or])
    · have heq : x = (1, 0) := Prod.ext hright hx0
      exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, or_true])
end PoincareMT.aY.dO.aef
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
private theorem aa4J
    {E F : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] {S W : Set E} {T : Set F} {a b : E}
    (H : S ≃ₜ T) (hH : H.f8)
    (hW : c8 ℝ W {a, b}) (hWS : W ⊆ S)
    (p : I01 ≃ₜ W) (hp : p.f8)
    (hp0 : (p (0 : unitInterval) : E) = a)
    (hp1 : (p (1 : unitInterval) : E) = b) :
    ∃ (V : Set F) (q : I01 ≃ₜ V),
      c8 ℝ V {(q (0 : unitInterval) : F), (q (1 : unitInterval) : F)} ∧
      q.f8 ∧
      (∀ t : I01, (q t : F) = H ⟨p t, hWS (p t).property⟩) ∧
      V = (fun x : S => (H x : F)) '' (Subtype.val ⁻¹' W) := by
  obtain ⟨f, hf, hval⟩ := hH
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    have hsub : (⟨x, hx⟩ : S) = ⟨y, hy⟩ :=
      H.injective (Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm)))
    exact congrArg (fun z : S => (z : E)) hsub
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfW : fF f W := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hWS)
  obtain ⟨j, hj, aOM⟩ := hfW.akI (hinj.mono hWS)
  let q := p.trans j
  have abR (t : I01) : (q t : F) = f (p t) := aOM (p t)
  have hball : c8 ℝ (f '' W)
      {(q (0 : unitInterval) : F), (q (1 : unitInterval) : F)} := by
    have h := hW.image hfW (hinj.mono hWS)
    rw [image_pair] at h
    simpa only [abR, hp0, hp1] using h
  refine ⟨f '' W, q, hball, hp.trans hj, ?_, ?_⟩
  · intro t
    exact (abR t).trans (hval ⟨p t, hWS (p t).property⟩).symm
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWS hx⟩, hx, hval ⟨x, hWS hx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x).symm⟩
theorem q1N
    {E0 E1 E2 F X ι : Type*}
    [Qa E0] [Qc ℝ E0] [FiniteDimensional ℝ E0]
    [Qa E1] [Qc ℝ E1] [FiniteDimensional ℝ E1]
    [Qa E2] [Qc ℝ E2] [FiniteDimensional ℝ E2]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qd X] (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S0 Q0 W0 : Set E0} {S1 Q1 L1 R1 : Set E1} {S2 Q2 W2 : Set E2}
    {a0 b0 : E0} {aL bL aR bR : E1} {a2 b2 : E2}
    (hS0 : c8 P2 S0 Q0) (hS1 : c8 P2 S1 Q1)
    (hS2 : c8 P2 S2 Q2)
    (hW0 : c8 ℝ W0 {a0, b0})
    (hL1 : c8 ℝ L1 {aL, bL})
    (hR1 : c8 ℝ R1 {aR, bR})
    (hW2 : c8 ℝ W2 {a2, b2})
    (bzj : W0 ⊆ Q0) (khZ : L1 ⊆ Q1) (eCY : R1 ⊆ Q1) (kh0 : W2 ⊆ Q2)
    (hdisj : Disjoint L1 R1)
    (hab0 : a0 ≠ b0) (c2i : aL ≠ bL) (hab2 : a2 ≠ b2)
    (p0 : I01 ≃ₜ W0) (pL : I01 ≃ₜ L1) (pR : I01 ≃ₜ R1) (p2 : I01 ≃ₜ W2)
    (hp0 : p0.f8) (hpL : pL.f8)
    (hpR : pR.f8) (hp2 : p2.f8)
    (bBu : (p0 (0 : unitInterval) : E0) = a0)
    (bvx : (p0 (1 : unitInterval) : E0) = b0)
    (dIR : (pL (0 : unitInterval) : E1) = aL)
    (dIS : (pL (1 : unitInterval) : E1) = bL)
    (ehz : (pR (0 : unitInterval) : E1) = aR)
    (ehA : (pR (1 : unitInterval) : E1) = bR)
    (iwq : (p2 (0 : unitInterval) : E2) = a2)
    (eU6 : (p2 (1 : unitInterval) : E2) = b2)
    {f0 : E0 → X} {f1 : E1 → X} {f2 : E2 → X}
    (hf0 : e5 e f0 S0) (hf1 : e5 e f1 S1)
    (hf2 : e5 e f2 S2)
    (iRx : ∀ t : I01, f0 (p0 t) = f1 (pL t))
    (iRy : ∀ t : I01, f1 (pR t) = f2 (p2 t)) :
    ∃ (B0 : Set E0) (B1 : Set E1) (V D : Set P2) (B2 : Set E2)
      (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (q : I01 ≃ₜ V)
      (m : (TR ∪ TL : Set P2) ≃ₜ TR) (m2 : S2 ≃ₜ TL) (g : P2 → X),
      c8 ℝ B0 {a0, b0} ∧
      c8 ℝ B1 {aL, bL} ∧
      W0 ∪ B0 = Q0 ∧ W0 ∩ B0 = {a0, b0} ∧
      L1 ∪ B1 = Q1 ∧ L1 ∩ B1 = {aL, bL} ∧
      V = (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' R1) ∧
      q.f8 ∧
      (∀ t : I01, (q t : P2) = n1 ⟨pR t, hS1.1 (eCY (pR t).property)⟩) ∧
      c8 ℝ D
        {(q (0 : unitInterval) : P2), (q (1 : unitInterval) : P2)} ∧
      c8 ℝ B2 {a2, b2} ∧
      V ∪ D = (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
        (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1) ∧
      V ∩ D = {(q (0 : unitInterval) : P2), (q (1 : unitInterval) : P2)} ∧
      W2 ∪ B2 = Q2 ∧ W2 ∩ B2 = {a2, b2} ∧
      n0.f8 ∧ n1.f8 ∧ m.f8 ∧ m2.f8 ∧
      (∀ t : I01,
        (n0 ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩ : P2) =
          n1 ⟨pL t, hS1.1 (khZ (pL t).property)⟩) ∧
      (∀ (t : I01) (z : (TR ∪ TL : Set P2)), (z : P2) = q t →
        (m z : P2) = m2 ⟨p2 t, hS2.1 (kh0 (p2 t).property)⟩) ∧
      (∀ (x : S0) (y : S1), (n0 x : P2) = n1 y ↔
        ∃ t : I01, (x : E0) = p0 t ∧ (y : E1) = pL t) ∧
      (∀ (z : (TR ∪ TL : Set P2)) (y : S2), (m z : P2) = m2 y ↔
        ∃ t : I01, (z : P2) = q t ∧ (y : E2) = p2 t) ∧
      (∀ (x : S0) (y : S2),
        (m ⟨n0 x, Or.inl (n0 x).property⟩ : P2) ≠ m2 y) ∧
      e5 e g (TR ∪ TL) ∧
      (∀ x : S0, g (m ⟨n0 x, Or.inl (n0 x).property⟩) = f0 x) ∧
      (∀ x : S1, g (m ⟨n1 x, Or.inr (n1 x).property⟩) = f1 x) ∧
      (∀ x : S2, g (m2 x) = f2 x) ∧
      g '' (TR ∪ TL) = (f0 '' S0 ∪ f1 '' S1) ∪ f2 '' S2 ∧
      c8 P2 (TR ∪ TL)
        ((fun x : (TR ∪ TL : Set P2) => (m x : P2)) '' (Subtype.val ⁻¹' D) ∪
         (fun x : S2 => (m2 x : P2)) '' (Subtype.val ⁻¹' B2)) ∧
      ∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        ((fun x : S0 => (m ⟨n0 x, Or.inl (n0 x).property⟩ : P2)) ''
          {x : S0 | f0 x ∈ Z} ∪
         (fun x : S1 => (m ⟨n1 x, Or.inr (n1 x).property⟩ : P2)) ''
          {x : S1 | f1 x ∈ Z}) ∪
        (fun x : S2 => (m2 x : P2)) '' {x : S2 | f2 x ∈ Z} := by
  obtain ⟨B0, B1, n0, n1, p, g01, hB0, hB1, mRm, q1X, mRn, aa4L,
      hn0, hn1, _, _, _, hr7, hnp1, hg01, aYq, aWN, aa4M, kh1, aa4N⟩ :=
    khQ e lV hS0 hS1 hW0 hL1 bzj khZ
      hab0 c2i p0 pL hp0 hpL bBu bvx dIR dIS hf0 hf1 iRx
  let Q01 := (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
    (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1)
  have hR1B : R1 ⊆ B1 := by
    intro x hx
    have hxQ : x ∈ L1 ∪ B1 := q1X.symm.subset (eCY hx)
    exact hxQ.resolve_left (fun hxL => Set.disjoint_left.mp hdisj hxL hx)
  obtain ⟨V, q, hV, hq, abR, hVeq⟩ :=
    aa4J n1 hn1 hR1 (eCY.trans hS1.1) pR hpR ehz ehA
  have hVQ : V ⊆ Q01 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hVeq.subset hy
    exact Or.inr ⟨x, hR1B hx, rfl⟩
  have rP : (q (0 : unitInterval) : P2) ≠ (q (1 : unitInterval) : P2) := by
    intro h
    have h01 := congrArg (fun t : unitInterval => (t : ℝ)) (q.injective (Subtype.ext h))
    norm_num at h01
  have hagree (t : I01) : g01 (q t) = f2 (p2 t) := by
    rw [abR]
    exact (aWN ⟨pR t, hS1.1 (eCY (pR t).property)⟩).trans (iRy t)
  obtain ⟨D, B2, m, m2, r, g, hD, hB2, hVD, hW2B, hVDi, aa4S,
      hm, hm2, _, _, _, hmr, mRo, hg, q1Y, q1Z, him, hball, hpre⟩ :=
    khQ e lV kh1 hS2 hV hW2 hVQ kh0
      rP hab2 q p2 hq hp2 rfl rfl iwq eU6 hg01 hf2 hagree
  have q12 (x : S0) : g (m ⟨n0 x, Or.inl (n0 x).property⟩) = f0 x :=
    (q1Y ⟨n0 x, Or.inl (n0 x).property⟩).trans (aYq x)
  have q13 (x : S1) : g (m ⟨n1 x, Or.inr (n1 x).property⟩) = f1 x :=
    (q1Y ⟨n1 x, Or.inr (n1 x).property⟩).trans (aWN x)
  refine ⟨B0, B1, V, D, B2, n0, n1, q, m, m2, g,
    hB0, hB1, mRm, mRn, q1X, aa4L, hVeq, hq, abR,
    hD, hB2, hVD, hVDi, hW2B, aa4S, hn0, hn1, hm, hm2,
    fun t => (hr7 t).trans (hnp1 t).symm, ?_, ?_, ?_, ?_,
    hg, q12, q13, q1Z,
    ?_, hball, ?_⟩
  · intro t z hz
    have hzeq : z = ⟨q t, kh1.1 (hVQ (q t).property)⟩ := Subtype.ext hz
    rw [hzeq]
    exact (hmr t).trans (mRo t).symm
  · exact e2s (bzj.trans hS0.1)
      (khZ.trans hS1.1) n0 n1 p0 pL p hr7 hnp1
  · exact e2s (hVQ.trans kh1.1)
      (kh0.trans hS2.1) m m2 q p2 r hmr mRo
  · intro x y hxy
    obtain ⟨t, ht, _⟩ :=
      (e2s (hVQ.trans kh1.1)
        (kh0.trans hS2.1) m m2 q p2 r hmr mRo _ y).mp hxy
    obtain ⟨s, _, hs⟩ :=
      (e2s (bzj.trans hS0.1)
        (khZ.trans hS1.1) n0 n1 p0 pL p hr7 hnp1 x
        ⟨pR t, hS1.1 (eCY (pR t).property)⟩).mp (ht.trans (abR t))
    exact Set.disjoint_left.mp hdisj (hs.symm ▸ (pL s).property) (pR t).property
  · rwa [aa4M] at him
  · intro Z
    ext y
    constructor
    · intro hy
      rcases (hpre Z).subset hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases (aa4N Z).subset ⟨x.property, hx⟩ with
          ⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩
        · refine Or.inl (Or.inl ⟨z, hz, ?_⟩)
          exact congrArg (fun w : (TR ∪ TL : Set P2) => (m w : P2)) (Subtype.ext hzx)
        · refine Or.inl (Or.inr ⟨z, hz, ?_⟩)
          exact congrArg (fun w : (TR ∪ TL : Set P2) => (m w : P2)) (Subtype.ext hzx)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (m ⟨n0 x, Or.inl (n0 x).property⟩).property, ?_⟩
        change g (m ⟨n0 x, Or.inl (n0 x).property⟩) ∈ Z
        rw [q12]
        exact hx
      · refine ⟨Or.inl (m ⟨n1 x, Or.inr (n1 x).property⟩).property, ?_⟩
        change g (m ⟨n1 x, Or.inr (n1 x).property⟩) ∈ Z
        rw [q13]
        exact hx
      · refine ⟨Or.inr (m2 x).property, ?_⟩
        change g (m2 x) ∈ Z
        rw [q1Z]
        exact hx
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
def aSq.project
    {M ι : Type*} [Qd M]
    {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {st : Stage e S f r C} {R wS : Set M}
    {base : wS} {J : Subgroup (FundamentalGroup wS base)}
    (disk : aSq st R wS base J)
    (aAx : IsOpenEmbedding st.projection) :
    khJ e R wS base J where
  map := st.projection ∘ disk.map
  rim := disk.rim
  afd := disk.afd.project st.bbv st.projection.continuous
    st.bxG (fun k x _ ↦ congrFun (st.ci8 k) x)
  embedding := aAx.isEmbedding.comp disk.embedding
  inside := disk.inside
  brW := disk.brW
  bYU := by
    intro x
    have h := disk.bYU x
    rwa [st.bNu R] at h
  aFh := disk.aFh
  outside := disk.outside
end Geometry.aaU
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
theorem rao
    {E : Type*} [Qa E] [Qc ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) (s : Finset E) :
    p ∈ (K.m6 s).space ↔ s ⊆ {p} := by
  classical
  have hpB := K.gRC hp
  constructor
  · intro hx
    obtain ⟨f, hf, hpf⟩ := mem_space_iff.mp hx
    have hmem := (K.aaB.vertex_mem_convexHull_iff hpB hf.1).mp hpf
    obtain ⟨t, ht, hst, htp⟩ := hf.2 p hmem
    have aWL : t.centroid ℝ id = ({p} : Finset E).centroid ℝ id := by
      simpa only [Finset.centroid_singleton, id_eq] using htp
    have cZp : t = {p} := congrArg Subtype.val
      (K.aGt (a₁ := ⟨t, ht⟩) (a₂ := ⟨{p}, hp⟩) aWL)
    exact cZp ▸ hst
  · intro hs
    apply (K.m6 s).vertices_subset_space
    exact ⟨hpB, fun x hx => by
      have hxp : x = p := Finset.mem_singleton.mp hx
      subst x
      exact ⟨{p}, hp, hs, Finset.centroid_singleton ℝ id p⟩⟩
local notation "I" => Icc (0 : ℝ) 1
theorem ablY
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (K A Fr : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (fwp : Fr ≤ K)
    (b : I ≃ₜ A.space)
    (kS : A.space ∩ Fr.space =
      {(b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)})
    {n : ℕ} (p : Fin (n + 2) → E) (t : Fin (n + 3) → I)
    (hp : Function.Injective p) (ht : StrictMono t)
    (ht0 : t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    (ht1 : t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
    (am4 : A.vertices = range p)
    (hsub : ∀ i : Fin (n + 2), Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ⊆ I)
    (axis : ∀ i : Fin (n + 2), Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ≃ₜ
      ↥((K.m6 {p i}).space ∩ A.space))
    (aas : ∀ i x, (axis i x : E) = (b ⟨x, hsub i x.property⟩ : E)) :
    p 0 = (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∧
    p (Fin.last (n + 1)) = (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∧
    ∀ i, p i ∈ Fr.vertices ↔ i = 0 ∨ i = Fin.last (n + 1) := by
  classical
  have hfinite : (A.space ∩ Fr.space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have ablZ : (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∈ Fr.space :=
    (kS.symm.subset (mem_insert _ _)).2
  have abl0 : (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∈ Fr.space :=
    (kS.symm.subset (mem_insert_of_mem _ (mem_singleton _))).2
  have hzero := dZA hAK fwp hfinite
    (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩).property ablZ
  have hone := dZA hAK fwp hfinite
    (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩).property abl0
  have jG (i : Fin (n + 2)) : (b (t i.castSucc) : E) ∈
      (K.m6 {p i}).space := by
    let x : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) :=
      ⟨t i.castSucc, le_rfl, (ht Fin.castSucc_lt_succ).le⟩
    have hx := (axis i x).property.1
    rwa [aas i x] at hx
  have j4 (i : Fin (n + 2)) : (b (t i.succ) : E) ∈
      (K.m6 {p i}).space := by
    let x : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) :=
      ⟨t i.succ, (ht Fin.castSucc_lt_succ).le, le_rfl⟩
    have hx := (axis i x).property.1
    rwa [aas i x] at hx
  have hp0 : p 0 = (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) := by
    have hx := jG 0
    rw [Fin.castSucc_zero, ht0] at hx
    have hs := (rao K (hAK hzero.1) {p 0}).mp hx
    exact Finset.mem_singleton.mp (hs (Finset.mem_singleton_self _))
  have hp1 : p (Fin.last (n + 1)) = (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) := by
    have hx := j4 (Fin.last (n + 1))
    rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from Fin.ext rfl, ht1] at hx
    have hs := (rao K (hAK hone.1) {p (Fin.last (n + 1))}).mp hx
    exact Finset.mem_singleton.mp (hs (Finset.mem_singleton_self _))
  refine ⟨hp0, hp1, ?_⟩
  intro i
  constructor
  · intro hi
    have hiA : p i ∈ A.space := A.vertices_subset_space
      (am4.symm.subset (mem_range_self i))
    have hh := kS.subset ⟨hiA, Fr.vertices_subset_space hi⟩
    rw [← hp0, ← hp1] at hh
    rcases hh with hh | hh
    · exact Or.inl (hp hh)
    · exact Or.inr (hp (mem_singleton_iff.mp hh))
  · rintro (rfl | rfl)
    · exact hp0 ▸ hzero.2
    · exact hp1 ▸ hone.2
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.abpd
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {j : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x)) :
    ∃ L : SimplicialComplex ℝ (V2 × V2), L.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion (j z.1)) =
          step.projection (step.inclusion (j z.2)) ∧ z.1 ≠ z.2} := by
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ j
  have hp : e5 s.charts p K.space :=
    hj.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ => congrFun (step.ci8 k) x)
  have hlocal : IsLocallyInjective (fun x : K.space => p x) :=
    step.dt3.isLocallyInjective.comp_right hji.continuous hji.injective
  exact hp.mVn s.compatible K hK hlocal
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z
open Set Topology Geometry unitInterval
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [Qa U] [Qc ℝ U] [FiniteDimensional ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qd M] [T2Space M] [LocallyCompactSpace M]
theorem aa1p
    (e : ι → OpenPartialHomeomorph M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    {f : U → M} (hf : e5 e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (C : Set M) (s0 st : Stage e S f r C),
      IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      (∀ (Y : Type (max w v)) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → st.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False) ∧
      ∃ (z : st.Carrier → ℝ) (c : ℝ) (N : Set st.Carrier),
        c ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧ Continuous z ∧
        N = {x | st.projection x ∈ R ∧ c ≤ z x} ∧
        IsCompact N ∧ IsCompact {x | c ≤ z x} ∧
        st.af8 '' S.space ⊆ interior {x | c ≤ z x} ∧
        st.af8 '' S.space ⊆ N ∧
        (∀ x ∈ frontier N,
          ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph st.Carrier E),
            ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ jz E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        (∀ x ∈ frontier (st.projection ⁻¹' R), z x = c →
          ∃ (ell eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph st.Carrier E),
            ell.contLinear u = 1 ∧ ell.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ ell (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ jz E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier (st.projection ⁻¹' R) ∧ c ≤ z y) ↔
                (ell (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = c ∧ st.projection y ∈ R) ↔ (ell (B y) = 0 ∧ eta (B y) ≤ 0)) ∧
        ∃ (a : C(N, N))
          (H : (ContinuousMap.id N).HomotopyRel a
            (Subtype.val ⁻¹' (st.af8 '' S.space))),
          range a = Subtype.val ⁻¹' (st.af8 '' S.space) ∧
          (∀ (tau : I) (x : N), (x : st.Carrier) ∈ frontier (st.projection ⁻¹' R) →
            (H (tau, x) : st.Carrier) ∈ frontier (st.projection ⁻¹' R)) ∧
          ∃ (p : Finset N) (F : st.Carrier → (p → ℝ × E))
            (K L : SimplicialComplex ℝ (p → ℝ × E)) (J : N ≃ₜ K.space),
            Continuous F ∧
            (∀ k, k7 (F ∘ (st.charts k).symm) (st.charts k).target) ∧
            K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
            K.space = F '' N ∧ L.space = F '' frontier N ∧
            (∀ x : N, (J x : (p → ℝ × E)) = F x) ∧
            (∀ x : N, (J x : (p → ℝ × E)) ∈ L.space ↔ (x : st.Carrier) ∈ frontier N) ∧
            (∀ x ∈ N, ∃ (k : st.Index) (V : Set st.Carrier) (b : (p → ℝ × E) →ᴬ[ℝ] E),
              IsOpen V ∧ x ∈ V ∧ V ⊆ (st.charts k).source ∧
                EqOn (b ∘ F) (st.charts k) V) ∧
            ∀ [Fintype K.vertices],
              let A := K.lJ.toPreAbstractSimplicialComplex
              LinearMap.ker (ak5 A) = LinearMap.range (apR A) ∧
                LinearMap.range (ak5 A).dualMap =
                  LinearMap.ker (apR A).dualMap := by
  obtain ⟨r, W, _, q, C, s0, _, _, _, hCW, hr, aYp, _, _,
    bMZ, hF, hs0, j8⟩ :=
    q0A e lV hcover S hS hf v0 hfR fq
  have aa1q : ∃ st : Stage e S f r C, Reaches s0 st ∧
      ∀ (Y : Type (max w v)) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → st.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False :=
    aa1i q bMZ hF hS v0 hr aYp s0
  obtain ⟨st, hreach, hterm⟩ := aa1q
  obtain ⟨z, c, hc, hz, _, hP, hN, hAP, hAN, dIJ, cW, aij⟩ :=
    st.mO1 hS hfR hR hr aYp
      (fun x hx => (j8 x (hCW hx)).1)
      (fun x hx => (j8 x (hCW hx)).2.1) fq
  let N : Set st.Carrier := {x | st.projection x ∈ R ∧ c ≤ z x}
  obtain ⟨a, H, ha, bDZ⟩ := dIJ
  obtain ⟨p, F, K, L, J, hFc, akw, hK, hLK, hL, hKs, hLs, hJF, hbound, r8⟩ :=
    OpenPartialHomeomorph.dXB
      st.charts st.compatible st.cover hN cW
  refine ⟨r, C, s0, st, hs0, hreach, hterm, z, c, N, hc, hz, rfl,
    hN, hP, hAP, hAN, cW, aij, a, H, ha, bDZ,
    p, F, K, L, J, hFc, akw, hK, hLK, hL, hKs, hLs, hJF, hbound, r8, ?_⟩
  intro aa1r
  have j6 (x : st.Carrier) : st.endpoint x ∈ st.af8 '' S.space := by
    rw [← st.ci6]
    exact mem_range_self x
  have eAF (x : N) : (a x : st.Carrier) ∈ st.af8 '' S.space :=
    ha.subset (mem_range_self x)
  let B := K.buq.trans J.symm
  exact ⟨khj
    K.lJ.toPreAbstractSimplicialComplex
    K.lJ.singleton_mem hAN st.deformation j6 H eAF B hterm,
    q0G K.lJ.toPreAbstractSimplicialComplex
      K.lJ.singleton_mem hAN st.deformation j6 H eAF B hterm⟩
end Geometry.aaU
end
section
open Set Geometry
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] [Qd X]
theorem aa04
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : SimplicialComplex ℝ E)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)))
    {p : E} (hp : p ∈ K.vertices) [Fintype (K.aaQ {p}).vertices] :
    LinearMap.ker
        (ak5 (K.aaQ {p}).lJ.toPreAbstractSimplicialComplex) =
      LinearMap.range
        (apR
          (K.aaQ {p}).lJ.toPreAbstractSimplicialComplex) := by
  classical
  have ayf := aa1S K hK A H g hg fq ac6 p hp
  by_cases hpA : p ∈ A.space
  · let : ContractibleSpace (K.aaQ {p}).space := ayf.1 hpA
    exact (K.aaQ {p}).q0W
  · obtain ⟨oq⟩ := ayf.2 hpA
    let : SimplyConnectedSpace (Metric.sphere (0 : V3) 1) :=
      ftt.1
    let : LocallyPathConnectedSpace (Metric.sphere (0 : V3) 1) :=
      ftt.2
    let : SimplyConnectedSpace (K.aaQ {p}).space :=
      oq.toHomotopyEquiv.simplyConnectedSpace
    let : LocallyPathConnectedSpace (K.aaQ {p}).space :=
      oq.isOpenEmbedding.locallyPathConnectedSpace
    exact (K.aaQ {p}).mPC
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {M ι α : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {st : Stage e S f r C} {R wS : Set M}
  {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
theorem aSq.aa1l
    (old : aSq st R wS base aEH)
    (F : α → I → st.Carrier ≃ₜ st.Carrier)
    (hF : ∀ a, Qj (fun z : I × st.Carrier ↦ F a z.1 z.2))
    (hzero : ∀ a x, F a 0 x = x)
    (hPL : ∀ a i j, (st.charts i).symm.trans
      ((F a 1).toOpenPartialHomeomorph.trans (st.charts j)) ∈ jz V3)
    (wD : ∀ a u, (F a u) ⁻¹' (st.projection ⁻¹' R) = st.projection ⁻¹' R)
    (hmark : ∀ a u, (F a u) ⁻¹' (st.projection ⁻¹' wS) = st.projection ⁻¹' wS)
    (l : List α) :
    ∃ (new : aSq st R wS base aEH) (eta : old.rim.Homotopy new.rim),
      new.map = a7j F l 1 ∘ old.map ∧
      (∀ u x, (eta (u, x) : M) =
        st.projection (a7j F l u (old.map x))) ∧
      new.aFh = old.aFh.trans (eta.evalAt ajf) := by
  let H := a7j F l
  have hH : Qj (fun z : I × st.Carrier ↦ H z.1 z.2) :=
    q0C F hF l
  have hH0 : ∀ x, H 0 x = x := q0E F 0 hzero l
  have hpre (A : Set st.Carrier) (hA : ∀ a u, (F a u) ⁻¹' A = A)
      (u : I) : (H u) ⁻¹' A = A := by
    change (a7j F l u) ⁻¹' A = A
    clear hH hH0 H
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (a7j F l u) ⁻¹' ((F a u) ⁻¹' A) = A
      rw [hA a u, ih]
  obtain ⟨_, _, _, _, _, _, oq, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := oq
  have bwL : e5 st.charts (H 1 ∘ old.map) D2 := by
    have iQN : e5 st.charts old.map K.space := hKD.symm ▸ old.afd
    rw [← hKD]
    change e5 st.charts
      (a7j F l 1 ∘ old.map) K.space
    clear hH hH0 hpre H
    induction l with
    | nil => exact iQN
    | cons a l ih =>
      exact ih.cwp K hK (F a 1) st.cover (hPL a)
  have dOW : Qj (fun x : Q2 ↦ old.map x) :=
    old.afd.continuousOn.comp_continuous continuous_subtype_val
      (fun x ↦ sphere_subset_closedBall x.property)
  have hmarked (u : I) (x : Q2) : st.projection (H u (old.map x)) ∈ wS := by
    change old.map x ∈ (H u) ⁻¹' (st.projection ⁻¹' wS)
    rw [hpre _ hmark u]
    change st.projection (old.map x) ∈ wS
    rw [old.brW x]
    exact (old.rim x).property
  let rim : C(Q2, wS) :=
    ⟨fun x ↦ ⟨st.projection (H 1 (old.map x)), hmarked 1 x⟩,
      (st.projection.continuous.comp ((H 1).continuous.comp dOW)).subtype_mk _⟩
  let eta : old.rim.Homotopy rim := {
    toFun := fun z ↦ ⟨st.projection (H z.1 (old.map z.2)), hmarked z.1 z.2⟩
    continuous_toFun := (st.projection.continuous.comp
      (hH.comp (continuous_fst.prodMk (dOW.comp continuous_snd)))).subtype_mk _
    map_zero_left := by
      intro x
      apply Subtype.ext
      change st.projection (H 0 (old.map x)) = (old.rim x : M)
      rw [hH0, old.brW x]
    map_one_left := fun _ ↦ rfl }
  let new : aSq st R wS base aEH := {
    map := H 1 ∘ old.map
    rim := rim
    afd := bwL
    embedding := (H 1).isEmbedding.comp old.embedding
    inside := by
      intro x hx
      change old.map x ∈ (H 1) ⁻¹' (st.projection ⁻¹' R)
      rw [hpre _ wD 1]
      exact old.inside hx
    brW := fun _ ↦ rfl
    bYU := by
      intro x
      have cW : (H 1) ⁻¹' frontier (st.projection ⁻¹' R) =
          frontier (st.projection ⁻¹' R) := by
        rw [(H 1).preimage_frontier, hpre _ wD 1]
      exact (Set.ext_iff.mp cW (old.map x)).trans (old.bYU x)
    aFh := old.aFh.trans (eta.evalAt ajf)
    outside := by
      rw [← eta.mOX old.aFh acZ]
      exact old.outside }
  exact ⟨new, eta, rfl, fun _ _ ↦ rfl, rfl⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {G M ι : Type*} [Qa G] [Qc ℝ G]
  [FiniteDimensional ℝ G] [Qe G] [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Stage.aa3u (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (wS : Set M) (bUO : wS ⊆ frontier R) (gamma : C(Q, wS))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (F : st.Carrier → G)
    (akw : ∀ i, k7 (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hAK : A ≤ K)
    (H : N ≃ₜ K.space) (hHF : ∀ x : N, (H x : G) = F x)
    (hAs : A.space = F '' frontier N) {base : wS}
    (p : Path base (gamma ajf))
    (J : Subgroup (FundamentalGroup wS base))
    (abY : p.auX (acZ.map gamma.continuous) ∉ J) :
    ∃ (L : SimplicialComplex ℝ G) (hLA : L.space ⊆ A.space) (mark : C(L.space, wS)),
      L.space = ((F ∘ st.af8) ∘ dYL) '' Icc (0 : ℝ) 1 ∧
      (∀ x : L.space, (mark x : M) = st.projection
        (H.symm ⟨x, SimplicialComplex.zV hAK (hLA x.property)⟩)) ∧
      L.faces.Finite ∧ (∀ s ∈ L.faces, s.card ≤ 2) ∧
      ∃ (B : A.lJ.pZ.ConnectedComponent),
        L.space ⊆ (A.abX B).space ∧
        ∃ (v : L.vertices) (c : L.lJ.pZ.Walk v v)
          (q : Path base (mark ⟨v, L.vertices_subset_space v.property⟩)),
          c.IsCycle ∧ q.auX
            ((L.bBq c).map mark.continuous) ∉ J := by
  classical
  obtain ⟨hPL, hA, j, hj⟩ := st.aa1f
    hSD hN hDN hNR wS bUO gamma hpair F akw K A H hHF hAs
  obtain ⟨L, himage, mark, oD, hmark, hL, hdim, v, c, q, hc, hout⟩ :=
    q93 hPL gamma j hj p J abY
  have hLA : L.space ⊆ A.space := himage.trans hA
  have hconnected : IsConnected L.space := by
    rw [oD]
    exact (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).image _
      (q1d hPL).1.continuousOn
  obtain ⟨B, hB⟩ := A.fvN
    (hK.subset hAK) hconnected hLA
  refine ⟨L, hLA, mark, oD, ?_, hL, hdim, B, hB, v, c, q, hc, hout⟩
  intro x
  obtain ⟨y, hy, hyx⟩ := himage x.property
  have hyS : y ∈ S.space := hSD.symm.subset (sphere_subset_closedBall hy)
  have hyN : st.af8 y ∈ N := hDN (mem_image_of_mem st.af8 hyS)
  have heq : (⟨(x : G), himage x.property⟩ : (F ∘ st.af8) '' Q) =
      ⟨F (st.af8 y), mem_image_of_mem (F ∘ st.af8) hy⟩ :=
    Subtype.ext hyx.symm
  have wL : H.symm
      ⟨(x : G), SimplicialComplex.zV hAK (hLA x.property)⟩ =
        ⟨st.af8 y, hyN⟩ := by
    apply H.injective
    rw [H.apply_symm_apply]
    apply Subtype.ext
    rw [hHF]
    exact hyx.symm
  rw [hmark x, heq, hj ⟨y, hy⟩, wL]
  exact ((st.source_eq y hyS).trans (hpair ⟨y, hy⟩)).symm
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem aa7x
    {X : Type*} [Qd X] {Z : Set X} {base v : Z}
    (g : V2 → X) (hg : ContinuousOn g D2) (hmark : ∀ x ∈ Q2, g x ∈ Z)
    (rho : Path v v) (p : Path base v)
    (htrace : ∀ t, (rho t : X) = g (acZ t)) :
    ∃ (rim : C(Q2, Z)) (aFh : Path base (rim ajf)),
      (∀ x : Q2, g x = (rim x : X)) ∧
      aFh.auX (acZ.map rim.continuous) =
        p.auX rho := by
  let rim : C(Q2, Z) := ⟨fun x ↦ ⟨g x, hmark x x.property⟩,
    (hg.comp_continuous continuous_subtype_val
      (fun x ↦ sphere_subset_closedBall x.property)).subtype_mk _⟩
  have hv : rim ajf = v := by
    apply Subtype.ext
    change g ajf = (v : X)
    simpa using (htrace 0).symm
  have jD : acZ.map rim.continuous = rho.cast hv hv := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (htrace t).symm
  refine ⟨rim, p.cast rfl hv, fun _ ↦ rfl, ?_⟩
  rw [jD]
  rfl
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
def a7l (t : ℝ) : Set C3 :=
  (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ {t}
def bYY (t : ℝ) : a7l t := ⟨((0, 0), t), by
  norm_num [a7l]⟩
private theorem mW2 (t : ℝ) : Convex ℝ (a7l t) :=
  ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod (convex_singleton t)
theorem aa9D
    {X : Type*} [Qd X] {b : ℝ} (hb : b < 1)
    (t : unitInterval) (a9D positive : Bool) :
    ∃ (a c : a7l (t : ℝ)) (p : Path a c)
      (ra : Path (bYY t) a) (rc : Path (bYY t) c),
      (a : C3) = resolutionMap 0 a9D positive ((t : ℝ), -1) ∧
      (c : C3) = resolutionMap 0 a9D positive ((t : ℝ), 1) ∧
      (∀ s : unitInterval, (p s : C3) =
        resolutionMap b a9D positive ((t : ℝ), 2 * (s : ℝ) - 1)) ∧
      (∀ s : unitInterval, (ra s : C3) =
        AffineMap.lineMap ((0, 0), (t : ℝ)) (a : C3) (s : ℝ)) ∧
      (∀ s : unitInterval, (rc s : C3) =
        AffineMap.lineMap ((0, 0), (t : ℝ)) (c : C3) (s : ℝ)) ∧
      p.Homotopic (ra.symm.trans rc) ∧
      ∀ f : C(a7l (t : ℝ), X),
        (p.map f.continuous).Homotopic
          ((ra.map f.continuous).symm.trans (rc.map f.continuous)) := by
  have hres : Qj (resolutionMap b a9D positive) := by
    cases a9D with
    | false => exact (iUq b positive).1
    | true => exact (iUq b positive).2
  have hmem (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      resolutionMap b a9D positive ((t : ℝ), u) ∈ a7l (t : ℝ) := by
    have hp : ((t : ℝ), u) ∈ source := ⟨t.property, hu⟩
    cases a9D with
    | false =>
      exact ⟨((b3q hb.le positive).1 hp).1, rfl⟩
    | true =>
      exact ⟨((b3q hb.le positive).2 hp).1, rfl⟩
  let a : a7l (t : ℝ) :=
    ⟨resolutionMap b a9D positive ((t : ℝ), -1), hmem (-1) (by norm_num)⟩
  let c : a7l (t : ℝ) :=
    ⟨resolutionMap b a9D positive ((t : ℝ), 1), hmem 1 (by norm_num)⟩
  have u7 (s : unitInterval) : 2 * (s : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [s.property.1, s.property.2]
  have abgc : Qj
      (fun s : unitInterval => ((t : ℝ), 2 * (s : ℝ) - 1)) := by fun_prop
  let p : Path a c :=
    { toFun := fun s =>
        ⟨resolutionMap b a9D positive ((t : ℝ), 2 * (s : ℝ) - 1),
          hmem _ (u7 s)⟩
      continuous_toFun := (hres.comp abgc).subtype_mk _
      source' := by apply Subtype.ext; simp [a]
      target' := by apply Subtype.ext; norm_num [c] }
  let ra := Path.cU9 (a7l (t : ℝ)) (bYY t) a
    ((mW2 t).segment_subset (bYY t).property a.property)
  let rc := Path.cU9 (a7l (t : ℝ)) (bYY t) c
    ((mW2 t).segment_subset (bYY t).property c.property)
  have abf : p.Homotopic (ra.symm.trans rc) :=
    Path.e2J (mW2 t) Subset.rfl p
      (ra.symm.trans rc) (fun s => (p s).property)
      (fun s => ((ra.symm.trans rc) s).property)
  have aas (u : ℝ) (hu : |u| = 1) :
      resolutionMap b a9D positive ((t : ℝ), u) =
        resolutionMap 0 a9D positive ((t : ℝ), u) := by
    have hbound : b ≤ |((t : ℝ), u).2| := by simpa only [hu] using hb.le
    cases a9D with
    | false => exact (kkh positive _ hbound).1
    | true => exact (kkh positive _ hbound).2
  refine ⟨a, c, p, ra, rc, aas (-1) (by norm_num), aas 1 (by norm_num),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, abf, ?_⟩
  intro f
  have h := abf.map f
  rw [Path.map_trans, ← Path.map_symm] at h
  exact h
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry unitInterval
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
abbrev bBs {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V2) (j : V2 → t.Carrier)
    (Q : Qb t.Carrier V3)
    (B : Qb s.Carrier V3) (J : SimplicialComplex ℝ V3)
    (U : K.faces → Set t.Carrier) (R wS : Set M) (boundary : Bool) :=
  bjO step K K₀ K₁ j Q B J U R wS boundary
end Geometry.aaU
end
section
open Set
namespace Set
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem abPr {ι : Type*} [Finite ι]
    (S : ι → Set E) (T : ι → Set F) (d : ι → Bool → Set E)
    (a : Bool → E) (A : Bool → F) (c : ι → Bool → E)
    (L : Bool → E ≃L[ℝ] F)
    (hS : ∀ i, c8 ℝ (S i) {a false, a true})
    (hT : ∀ i, c8 ℝ (T i) {A false, A true})
    (hSi : Pairwise (fun i j => S i ∩ S j = {a false, a true}))
    (hTi : Pairwise (fun i j => T i ∩ T j = {A false, A true}))
    (hd : ∀ i j, c8 ℝ (d i j) {a j, c i j})
    (hds : ∀ i j, d i j ⊆ S i)
    (hDt : ∀ i j, L j '' d i j ⊆ T i)
    (ha : a false ≠ a true) (hA : A false ≠ A true)
    (hac : ∀ i j, a j ≠ c i j)
    (hdis : ∀ i, Disjoint (d i false) (d i true))
    (bc2 : ∀ i, Disjoint (L false '' d i false) (L true '' d i true))
    (hLa : ∀ j, L j (a j) = A j) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i j (x : d i j),
        (H ⟨x, mem_iUnion.mpr ⟨i, hds i j x.property⟩⟩ : F) = L j x) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      (∀ x : ⋃ i, S i, (H x : F) = A false ↔ (x : E) = a false) ∧
      (∀ x : ⋃ i, S i, (H x : F) = A true ↔ (x : E) = a true) ∧
      ∀ i j (x : ⋃ i, S i), (x : E) ∈ d i j ↔ (H x : F) ∈ L j '' d i j := by
  let D : ι → Bool → Set F := fun i j => L j '' d i j
  let C : ι → Bool → F := fun i j => L j (c i j)
  let e : ∀ i j, d i j ≃ₜ D i j := fun i j => (L j).toHomeomorph.image (d i j)
  have hD (i : ι) (j : Bool) : c8 ℝ (D i j) {A j, C i j} := by
    simpa only [D, C, image_pair, hLa j] using
      ((hd i j).dKG (L j)).1
  have he (i : ι) (j : Bool) : (e i j).f8 :=
    ((hd i j).dKG (L j)).2.1
  have hAC (i : ι) (j : Bool) : A j ≠ C i j := by
    intro h
    exact hac i j ((L j).injective ((hLa j).trans h))
  have hea (i : ι) (j : Bool) :
      (e i j ⟨a j, (hd i j).1 (Or.inl rfl)⟩ : F) = A j := hLa j
  have hec (i : ι) (j : Bool) :
      (e i j ⟨c i j, (hd i j).1 (Or.inr rfl)⟩ : F) = C i j := rfl
  obtain ⟨H, hH, aas, aiE, hfalse, aRU⟩ :=
    ac1d S T d D a A c C
      hS hT hSi hTi hd hD hds hDt ha hA hac hAC hdis bc2 e he hea hec
  refine ⟨H, hH, aas, aiE, hfalse, aRU, ?_⟩
  intro i j
  exact H.aH0 (e i j)
    ((hds i j).trans (subset_iUnion S i)) ((hDt i j).trans (subset_iUnion T i))
    (fun x => Subtype.ext (aas i j x))
end Set
end
section
open Set Geometry
namespace Set
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem abMB
    {C p n q w : Set E} {D P N Q W : Set F} {a b : E} {A B : F}
    (hp : c8 (ℝ × ℝ) p q)
    (hn : c8 (ℝ × ℝ) n q)
    (hP : c8 (ℝ × ℝ) P Q)
    (hN : c8 (ℝ × ℝ) N Q)
    (hc : p ∪ n = frontier C) (hC : p ∩ n = q)
    (hd : P ∪ N = frontier D) (hD : P ∩ N = Q)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {A, B})
    (hab : a ≠ b) (hAB : A ≠ B)
    (ha : a ∈ q) (hb : b ∈ q) (hA : A ∈ Q) (hB : B ∈ Q)
    (kZ : w \ {a, b} ⊆ p \ q)
    (bwM : W \ {A, B} ⊆ P \ Q) :
    ∃ e : frontier C ≃ₜ frontier D, e.f8 ∧
      (∀ x : frontier C, (x : E) ∈ p ↔ (e x : F) ∈ P) ∧
      (∀ x : frontier C, (x : E) ∈ n ↔ (e x : F) ∈ N) ∧
      ∀ x : frontier C, (x : E) ∈ w ↔ (e x : F) ∈ W := by
  obtain ⟨ew, hew, hewa, hewb⟩ := hw.e0f hW hab hAB
  have rP (x : w) : (x : E) ∈ ({a, b} : Set E) ↔
      (ew x : F) ∈ ({A, B} : Set F) := by
    simp only [mem_insert_iff, mem_singleton_iff, hewa, hewb]
  obtain ⟨ep, hep, _, rMp, hepq⟩ := hp.acY7 hP hw hW
    hab hAB ha hb hA hB kZ bwM ew hew rP
  have hnp : n ∩ p = q := (inter_comm n p).trans hC
  have hNP : N ∩ P = Q := (inter_comm N P).trans hD
  obtain ⟨H, hH, hHp, hHn, acZz⟩ :=
    hn.dgR hN hnp hNP ep hep hepq
  have hnc : n ∪ p = frontier C := (union_comm n p).trans hc
  have hnd : N ∪ P = frontier D := (union_comm N P).trans hd
  let e := (Homeomorph.setCongr hnc.symm).trans
    (H.trans (Homeomorph.setCongr hnd))
  have hwp : w ⊆ p := by
    intro x hx
    by_cases hm : x ∈ ({a, b} : Set E)
    · exact hp.1 (hm.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb))
    · exact (kZ ⟨hx, hm⟩).1
  have hWP : W ⊆ P := by
    intro x hx
    by_cases hm : x ∈ ({A, B} : Set F)
    · exact hP.1 (hm.elim (fun h => h.symm ▸ hA) (fun h => h.symm ▸ hB))
    · exact (bwM ⟨hx, hm⟩).1
  have anH (x : p) :
      (e ⟨x, hc ▸ Or.inl x.property⟩ : F) = ep x :=
    congrArg (fun y : (N ∪ P : Set F) => (y : F)) (hHp x)
  have hpos (x : frontier C) : (x : E) ∈ p ↔ (e x : F) ∈ P :=
    acZz ⟨x, hnc.symm ▸ x.property⟩
  refine ⟨e, hH.setCongr hnc hnd, hpos,
    fun x => hHn ⟨x, hnc.symm ▸ x.property⟩, ?_⟩
  intro x
  constructor
  · intro hx
    have hxp := hwp hx
    have heq := anH ⟨x, hxp⟩
    change (e x : F) = (ep ⟨x, hxp⟩ : F) at heq
    rw [heq]
    exact (rMp ⟨x, hxp⟩).mp hx
  · intro hx
    have hxp := (hpos x).mpr (hWP hx)
    have heq := anH ⟨x, hxp⟩
    change (e x : F) = (ep ⟨x, hxp⟩ : F) at heq
    exact (rMp ⟨x, hxp⟩).mpr (heq ▸ hx)
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acSg
    {B T d b k R : Set E} {upper g : E → ℝ}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (hcap : d ∩ T = b) (hdR : Disjoint d R)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    (hB : B = b ∪ k) (hbk : Disjoint b k)
    (hgb : ∀ x ∈ b, g x = 1) (hgk : ∀ x ∈ k, g x = 0)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKk : K.space = k)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    {t c : ℝ} (hc : 0 < c) (hct : c < t)
    (aZf : ∀ x ∈ b, c < upper x) (hHb : ∀ x ∈ b, A (H x) = t)
    {L : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = c} : Set E)} (hL : L.f8)
    (cjF : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      (L x : E) ∈ R ↔ upper x = c)
    (hLp : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (upper x = c ↔ (p : E × ℝ).2 = upper x)) :
    ∃ (f₀ f₁ : E → E),
      fF f₀ {x | x ∈ B ∧ c ≤ upper x} ∧
      fF f₁ {x | x ∈ k ∧ c ≤ upper x} ∧
      InjOn f₀ {x | x ∈ B ∧ c ≤ upper x} ∧
      (∀ (x : E) (hxB : x ∈ B) (hxu : c ≤ upper x),
        f₀ x = C ⟨(x, c), hxB, hc.le, hxu⟩) ∧
      (∀ (x : E) (hxk : x ∈ k) (hxu : c ≤ upper x),
        f₁ x = L ⟨x, hB.symm.subset (Or.inr hxk),
          by simpa only [hgk x hxk, mul_zero] using hc.le, hxu⟩) ∧
      ((T ∪ R) ∩ {x | A x = c}) =
        (f₀ '' b) ∪ ((f₀ '' {x | x ∈ k ∧ c ≤ upper x}) ∪ (R ∩ {x | A x = c})) ∧
      Disjoint (f₀ '' b)
        ((f₀ '' {x | x ∈ k ∧ c ≤ upper x}) ∪ (R ∩ {x | A x = c})) ∧
      Disjoint ((H '' d) ∩ {x | A x = c})
        (((H '' T) ∪ R) ∩ {x | A x = c}) ∧
      ∃ F : ((f₀ '' {x | x ∈ k ∧ c ≤ upper x}) ∪
          (R ∩ {x | A x = c}) : Set E) ≃ₜ
          (((H '' T) ∪ R) ∩ {x | A x = c} : Set E), F.f8 ∧
        (∀ x : (R ∩ {x | A x = c} : Set E),
          (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
        ∀ x : {x | x ∈ k ∧ c ≤ upper x},
          (F ⟨f₀ x, Or.inl ⟨x, x.property, rfl⟩⟩ : E) = f₁ x := by
  let S₀ : Set E := {x | x ∈ B ∧ c ≤ upper x}
  let S₁ : Set E := {x | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)}
  let w : Set E := {x | x ∈ k ∧ c ≤ upper x}
  let Rc : Set E := R ∩ {x | A x = c}
  have hb₀ : b ⊆ S₀ := fun x hx => ⟨hB.symm.subset (Or.inl hx), (aZf x hx).le⟩
  have hw₀ : w ⊆ S₀ := fun _ hx => ⟨hB.symm.subset (Or.inr hx.1), hx.2⟩
  have hS₀ : S₀ = b ∪ w := by
    ext x
    constructor
    · intro hx
      rcases hB.subset hx.1 with hxb | hxk
      · exact Or.inl hxb
      · exact Or.inr ⟨hxk, hx.2⟩
    · exact fun hx => hx.elim (fun hx => hb₀ hx) (fun hx => hw₀ hx)
  have hS₁ : S₁ = w := by
    ext x
    constructor
    · intro hx
      refine ⟨?_, hx.2.2⟩
      rcases hB.subset hx.1 with hxb | hxk
      · have htc : t ≤ c := by simpa only [hgb x hxb, mul_one] using hx.2.1
        exact (hct.not_ge htc).elim
      · exact hxk
    · intro hx
      refine ⟨hB.symm.subset (Or.inr hx.1), ?_, hx.2⟩
      simpa only [hgk x hx.1, mul_zero] using hc.le
  obtain ⟨L₀, hL₀, d00⟩ := hC.nkP A ju hc.le
  obtain ⟨f₀, hf₀, diw⟩ := hL₀
  obtain ⟨f₁, hf₁, gfr⟩ := hL
  have gfq := L₀.ku6 diw
  have i4A := L.ku6 gfr
  have rJ8 : fF f₁ w := hS₁ ▸ hf₁
  have hcopy := hf₀
  obtain ⟨N, hN, hNS, _⟩ := hcopy
  obtain ⟨W, hW, hWs⟩ := N.a2f K hN hK
  have hWw : W.space = w := by
    rw [hWs, hNS, hKk]
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨hw₀ hx, hx.1⟩⟩
  have hf₀w : fF f₀ w := by
    rw [← hWw]
    exact hf₀.restrict W hW (hWw.subset.trans hw₀)
  obtain ⟨e₀, he₀, e5V⟩ := hf₀w.akI (gfq.injOn.mono hw₀)
  obtain ⟨e₁, he₁, gfs⟩ :=
    rJ8.akI (hS₁ ▸ i4A.injOn)
  have aWG (x : S₀) : f₀ x ∈ Rc ↔ upper x = c := by
    have hmem : f₀ x ∈ R ↔ c = upper x := by rw [← diw, d00, aVp]
    exact ⟨fun hx => (hmem.mp hx.1).symm,
      fun hx => ⟨hmem.mpr hx.symm, by rw [← diw]; exact (L₀ x).property.2⟩⟩
  have a4L (x : w) : f₁ x ∈ Rc ↔ upper x = c := by
    let z : S₁ := ⟨x, hS₁.symm.subset x.property⟩
    have hmem : f₁ x ∈ R ↔ upper x = c := by rw [← gfr z]; exact cjF z
    exact ⟨fun hx => hmem.mp hx.1,
      fun hx => ⟨hmem.mpr hx, by rw [← gfr z]; exact (L z).property.2⟩⟩
  have ayt (x : w) (hx : upper x = c) : f₀ x = f₁ x := by
    let z : S₁ := ⟨x, hS₁.symm.subset x.property⟩
    obtain ⟨p, aVK, anH, jw⟩ := hLp z
    have hptop := jw.mp hx
    have hpR : (C p : E) ∈ R :=
      (aVp p).mpr (hptop.trans (congrArg upper aVK).symm)
    have hCp : (C p : E) = f₀ x := by
      rw [← diw ⟨x, hw₀ x.property⟩, d00]
      exact congrArg (fun p => (C p : E))
        (Subtype.ext (Prod.ext aVK (hptop.trans hx)))
    exact hCp.symm.trans ((hfix _ hpR).symm.trans (anH.symm.trans (gfr z)))
  obtain ⟨Jc, hJc, i4x⟩ := J.co9 hJ A c
  have i4y : Jc.space = Rc := by rw [i4x, hJR]
  obtain ⟨G, hG, hGR, hGw, _, _⟩ :=
    he₀.kt6 (q := {x | upper x = c}) he₁
      (fun x => by rw [e5V]; exact aWG ⟨x, hw₀ x.property⟩)
      (fun x => by rw [gfs]; exact a4L x)
      (fun x hx => by rw [e5V, gfs]; exact ayt x hx) Jc hJc i4y
  have hsource : (T ∪ R) ∩ {x | A x = c} = (f₀ '' b) ∪ ((f₀ '' w) ∪ Rc) := by
    rw [union_inter_distrib_right, ← gfq.image_eq]
    change (f₀ '' S₀) ∪ Rc = (f₀ '' b) ∪ ((f₀ '' w) ∪ Rc)
    rw [hS₀, image_union, union_assoc]
  have htarget : (f₁ '' w) ∪ Rc = ((H '' T) ∪ R) ∩ {x | A x = c} := by
    rw [← hS₁, i4A.image_eq]
    exact (union_inter_distrib_right _ _ _).symm
  have hsep : Disjoint (f₀ '' b) ((f₀ '' w) ∪ Rc) := by
    apply disjoint_union_right.mpr
    constructor
    · exact disjoint_image_image fun x hx y hy hxy =>
        disjoint_left.mp hbk hx ((gfq.injOn (hb₀ hx) (hw₀ hy) hxy).symm ▸ hy.1)
    · apply disjoint_left.mpr
      rintro y ⟨x, hx, rfl⟩ hyR
      exact (aZf x hx).ne' ((aWG ⟨x, hb₀ hx⟩).mp hyR)
  have e5R : Disjoint ((H '' d) ∩ {x | A x = c})
      (((H '' T) ∪ R) ∩ {x | A x = c}) := by
    apply disjoint_left.mpr
    rintro y ⟨⟨x, hxd, rfl⟩, hxA⟩ ⟨e5I, _⟩
    rcases e5I with hxT | hxR
    · have hxTb : x ∈ T := H.injective.mem_set_image.mp hxT
      exact hct.ne (hxA.symm.trans (hHb x (hcap.subset ⟨hxd, hxTb⟩)))
    · have hxr : x ∈ R := by
        have heq : H x = x := H.injective (hfix _ hxR)
        exact heq ▸ hxR
      exact disjoint_left.mp hdR hxd hxr
  let F := G.trans (Homeomorph.setCongr htarget)
  refine ⟨f₀, f₁, hf₀, rJ8, gfq.injOn, ?_, ?_, hsource, hsep, e5R,
    F, hG.setCongr rfl htarget, fun x => hGR x, ?_⟩
  · intro x hxB hxu
    exact (diw ⟨x, hxB, hxu⟩).symm.trans (d00 _)
  · intro x hxk hxu
    exact (gfr ⟨x, hB.symm.subset (Or.inr hxk),
      by simpa only [hgk x hxk, mul_zero] using hc.le, hxu⟩).symm
  · intro x
    change (G ⟨f₀ x, Or.inl ⟨x, x.property, rfl⟩⟩ : E) = f₁ x
    simpa only [e5V, gfs] using hGw x
end Homeomorph
end
section
open Set Metric Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [Qe E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]
theorem fuw
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hint : (0 : E) ∈ interior K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) (A : κ → E →ₗ[ℝ] ℝ) :
    ∃ (C : Set E) (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ)
      (H : (K.jZ 0).space ≃ₜ C),
      Ql C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧ H.f8 ∧
      (∀ x : (K.jZ 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ j (x : (K.jZ 0).space),
        (A j (H x : E) = 0 ↔ A j (x : E) = 0) ∧
        (0 ≤ A j (H x : E) ↔ 0 ≤ A j (x : E)) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let L := K.link 0
  have hL : L.faces.Finite := bGT hK 0
  let n := hL.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hL.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  let F : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image (fun j => (A j).toAffineMap)
  obtain ⟨R, hR, hRL, _, hRA⟩ :=
    L.bNi hL hn F
  have hlin := hRL.i4s
    (fun _ hs => cLt hs)
  have hrad : InjOn (NormedSpace.normalize : E → E) R.space :=
    K.ciF.mono hRL.aaN.subset
  let J := R.aNl hlin hrad
  have hJ : J.faces.Finite := cU2 hR hlin hrad
  have bpr : J.jZ 0 = J := R.rJk hlin hrad
  have a2e : (J.link 0).space = (K.link 0).space := by
    rw [show J.link 0 = R from R.kuT hlin hrad]
    exact hRL.aaN
  have dXS : (0 : E) ∈ interior (K.jZ 0).space := by
    obtain ⟨ε, hε, hsub⟩ := K.b3e hK hz
    have hV : interior K.space ∩ ball (0 : E) ε ⊆ (K.jZ 0).space :=
      fun _ hx => hsub ⟨interior_subset hx.1, hx.2⟩
    exact interior_maximal hV (isOpen_interior.inter isOpen_ball)
      ⟨hint, mem_ball_self hε⟩
  have hne : L.space.Nonempty := by
    obtain ⟨C, _, H, hC, _, hC0, _, _, _, fq, _⟩ :=
      K.kuU hK hz hint c
    obtain ⟨x, hx⟩ := nonempty_frontier_iff.mpr
      ⟨⟨0, interior_subset hC0⟩, hC.ne_univ⟩
    exact ⟨H.symm ⟨x, hC.isClosed.frontier_subset hx⟩,
      (fq _).mpr (by simpa only [H.apply_symm_apply] using hx)⟩
  have hJs : J.space = (K.jZ 0).space := by
    rw [R.coL hlin hrad (hRL.aaN.symm ▸ hne),
      hRL.aaN, ← fsy K hz]
    exact ((K.link 0).coL
      (fun _ hs => cLt hs) K.ciF hne).symm
  have hzJ : (0 : E) ∈ J.vertices := dJm hlin hrad
  have hJA (j : κ) : (J.link 0).aTV (A j).toAffineMap := by
    rw [show J.link 0 = R from R.kuT hlin hrad]
    exact hRA _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  obtain ⟨C, B, H, hC, hcv, hC0, hB, hrep, hH, fq, hmarks⟩ :=
    J.kuU
      hJ hzJ (hJs.symm ▸ dXS) c
  have hsource : (J.jZ 0).space = (K.jZ 0).space := by
    rw [bpr, hJs]
  let e := (Homeomorph.setCongr hsource.symm).trans H
  refine ⟨C, B, e, hC, hcv, hC0, hB, hrep, hH.setCongr hsource rfl, ?_, ?_⟩
  · intro x
    have h := fq ⟨x, hsource.symm.subset x.property⟩
    change ((x : E) ∈ (K.link 0).space) ↔
      (H ⟨x, hsource.symm.subset x.property⟩ : E) ∈ frontier C
    simpa only [a2e] using h
  · intro j x
    exact hmarks (A j) (hJA j) ⟨x, hsource.symm.subset x.property⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {X Y : Type*}
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.acPZ
    {s q : Set X} {t r : Set Y}
    (hs : c8 (ℝ × ℝ) s q)
    (ht : c8 (ℝ × ℝ) t r)
    (d u w : Bool → Set X) (D U W : Bool → Set Y)
    (a b : Bool → X) (A B : Bool → Y)
    (hd : ∀ i, c8 (ℝ × ℝ) (d i) (u i ∪ w i))
    (hds : ∀ i, d i ⊆ s)
    (hD : ∀ i, c8 (ℝ × ℝ) (D i) (U i ∪ W i))
    (hDt : ∀ i, D i ⊆ t)
    (hu : ∀ i, c8 ℝ (u i) {a i, b i}) (huq : ∀ i, u i ⊆ q)
    (hw : ∀ i, c8 ℝ (w i) {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (kZ : ∀ i, w i \ {a i, b i} ⊆ s \ q)
    (hU : ∀ i, c8 ℝ (U i) {A i, B i}) (hUr : ∀ i, U i ⊆ r)
    (hW : ∀ i, c8 ℝ (W i) {A i, B i}) (hAB : ∀ i, A i ≠ B i)
    (bwM : ∀ i, W i \ {A i, B i} ⊆ t \ r)
    (hdis : Disjoint (d false) (d true)) (bc2 : Disjoint (D false) (D true))
    (e : ∀ i, d i ≃ₜ D i) (he : ∀ i, (e i).f8)
    (dvy : ∀ i (x : d i), (x : X) ∈ u i ↔ (e i x : Y) ∈ U i)
    (c56 : ∀ i (x : d i), (x : X) ∈ w i ↔ (e i x : Y) ∈ W i)
    (bnd : q ≃ₜ r) (aq1 : bnd.f8)
    (hagree : ∀ i (x : u i), (bnd ⟨x, huq i x.property⟩ : Y) =
      (e i ⟨x, (hd i).1 (Or.inl x.property)⟩ : Y)) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ i (x : d i), H ⟨x, hds i x.property⟩ = ⟨e i x, hDt i (e i x).property⟩) ∧
      (∀ x : q, H ⟨x, hs.1 x.property⟩ = ⟨bnd x, ht.1 (bnd x).property⟩) ∧
      (∀ i (x : s), (x : X) ∈ d i ↔ (H x : Y) ∈ D i) ∧
      ∀ x : s, (x : X) ∈ q ↔ (H x : Y) ∈ r := by
  obtain ⟨E, hE, hEd, hEq, nkt, acP0⟩ :=
    hs.kdH ht
      (hd false) (hds false) (hD false) (hDt false)
      (hu false) (huq false) (hw false) (hab false) (kZ false)
      (hU false) (hUr false) (hW false) (hAB false) (bwM false)
      (e false) (he false) (dvy false) (c56 false) bnd aq1 (hagree false)
  obtain ⟨v, hv, hq, _, hc, hunion, hinter, _, geA⟩ :=
    hs.dua (hd false) (hds false)
      (hu false) (huq false) (hw false) (hab false) (kZ false)
  obtain ⟨V, hV, hr, _, hC, hUnion, aDG, _, daO⟩ :=
    ht.dua (hD false) (hDt false)
      (hU false) (hUr false) (hW false) (hAB false) (bwM false)
  let c := s \ (d false \ w false)
  let C := t \ (D false \ W false)
  have hcs : c ⊆ s := sdiff_subset
  have hCt : C ⊆ t := sdiff_subset
  have hwd : w false ⊆ d false := subset_union_right.trans (hd false).1
  have hWD : W false ⊆ D false := subset_union_right.trans (hD false).1
  let ew := (e false).aqz hwd hWD (c56 false)
  have gdp (x : w false) : E ⟨x, hds false (hwd x.property)⟩ =
      ⟨ew x, hDt false (hWD (ew x).property)⟩ := hEd ⟨x, hwd x.property⟩
  have hEw := E.aH0 ew (hwd.trans (hds false))
    (hWD.trans (hDt false)) gdp
  have hEc (x : s) : (x : X) ∈ c ↔ (E x : Y) ∈ C := by
    change ((x : X) ∈ s ∧ ¬ ((x : X) ∈ d false ∧ (x : X) ∉ w false)) ↔
      ((E x : Y) ∈ t ∧ ¬ ((E x : Y) ∈ D false ∧ (E x : Y) ∉ W false))
    simp only [x.property, (E x).property, true_and, nkt x, hEw x]
  have hEv (x : s) : (x : X) ∈ v ↔ (E x : Y) ∈ V := by
    rw [← geA, ← daO]
    exact and_congr (hEc x) (acP0 x)
  have hcb : w false ∪ v ⊆ s := hc.1.trans hcs
  have hCb : W false ∪ V ⊆ t := hC.1.trans hCt
  have hEb (x : s) : (x : X) ∈ w false ∪ v ↔ (E x : Y) ∈ W false ∪ V :=
    or_congr (hEw x) (hEv x)
  let bc := E.aqz hcb hCb hEb
  have e47 := hw false
  have gbv := hv
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJw, _⟩, _⟩, _⟩ := e47
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLv, _⟩, _⟩, _⟩ := gbv
  obtain ⟨K, hK, hKb⟩ := J.a8k L hJ hL
  rw [hJw, hLv] at hKb
  have hbc : bc.f8 := hE.aqz hcb hCb hEb K hK hKb
  have kuR : d true ⊆ c := by
    intro x hx
    exact ⟨hds true hx, fun h => disjoint_left.mp hdis h.1 hx⟩
  have nku : D true ⊆ C := by
    intro x hx
    exact ⟨hDt true hx, fun h => disjoint_left.mp bc2 h.1 hx⟩
  have rJc : u true ⊆ w false ∪ v := by
    intro x hx
    exact Or.inr (geA.subset
      ⟨kuR ((hd true).1 (Or.inl hx)), huq true hx⟩)
  have hU1b : U true ⊆ W false ∪ V := by
    intro x hx
    exact Or.inr (daO.subset
      ⟨nku ((hD true).1 (Or.inl hx)), hUr true hx⟩)
  have hp1 : w true \ {a true, b true} ⊆ c \ (w false ∪ v) := by
    intro x hx
    have hxd : x ∈ d true := (hd true).1 (Or.inr hx.1)
    refine ⟨kuR hxd, ?_⟩
    rintro (hxw | hxv)
    · exact disjoint_left.mp hdis (hwd hxw) hxd
    · exact (kZ true hx).2 (hq.subset (Or.inr hxv))
  have hP1 : W true \ {A true, B true} ⊆ C \ (W false ∪ V) := by
    intro x hx
    have hxD : x ∈ D true := (hD true).1 (Or.inr hx.1)
    refine ⟨nku hxD, ?_⟩
    rintro (hxW | hxV)
    · exact disjoint_left.mp bc2 (hWD hxW) hxD
    · exact (bwM true hx).2 (hr.subset (Or.inr hxV))
  have acP2 (x : u true) : (bc ⟨x, rJc x.property⟩ : Y) =
      (e true ⟨x, (hd true).1 (Or.inl x.property)⟩ : Y) :=
    (congrArg (fun y : t => (y : Y)) (hEq ⟨x, huq true x.property⟩)).trans
      (hagree true x)
  obtain ⟨ec, hec, hecd, rJd, _, _⟩ :=
    hc.kdH hC
      (hd true) kuR (hD true) nku
      (hu true) rJc (hw true) (hab true) hp1
      (hU true) hU1b (hW true) (hAB true) hP1
      (e true) (he true) (dvy true) (c56 true) bc hbc acP2
  have adq (x : d false) : (x : X) ∈ c ↔ (e false x : Y) ∈ C := by
    have hx : (x : X) ∈ c ↔ (x : X) ∈ w false := by
      rw [← hinter]
      simp only [c, mem_inter_iff, x.property, true_and]
    have hy : (e false x : Y) ∈ W false ↔ (e false x : Y) ∈ C := by
      rw [← aDG]
      simp only [C, mem_inter_iff, (e false x).property, true_and]
    exact hx.trans ((c56 false x).trans hy)
  have acP4 (x : X) (hxd : x ∈ d false) (hxc : x ∈ c) :
      (e false ⟨x, hxd⟩ : Y) = (ec ⟨x, hxc⟩ : Y) := by
    have hxw : x ∈ w false := hinter ▸ And.intro hxd hxc
    have hce : (ec ⟨x, hxc⟩ : Y) = (E ⟨x, hcs hxc⟩ : Y) :=
      congrArg (fun y : C => (y : Y)) (rJd ⟨x, Or.inl hxw⟩)
    exact (congrArg (fun y : t => (y : Y)) (hEd ⟨x, hxd⟩)).symm.trans hce.symm
  obtain ⟨H₀, hH₀, fxR, g0i⟩ :=
    Homeomorph.a8h (e false) ec (he false) hec adq acP4
  let H : s ≃ₜ t := (Homeomorph.setCongr hunion.symm).trans
    (H₀.trans (Homeomorph.setCongr hUnion))
  have hH : H.f8 := by
    obtain ⟨f, hf, hHf⟩ := hH₀
    rw [hunion] at hf
    exact ⟨f, hf, fun x => hHf ⟨x, hunion.symm ▸ x.property⟩⟩
  have aas (i : Bool) (x : d i) : H ⟨x, hds i x.property⟩ =
      ⟨e i x, hDt i (e i x).property⟩ := by
    apply Subtype.ext
    cases i with
    | false => exact fxR x
    | true =>
        exact (g0i ⟨x, kuR x.property⟩).trans
          (congrArg (fun y : C => (y : Y)) (hecd x))
  have fzg (x : q) : H ⟨x, hs.1 x.property⟩ =
      ⟨bnd x, ht.1 (bnd x).property⟩ := by
    apply Subtype.ext
    rcases hq.symm.subset x.property with hxu | hxv
    · exact (fxR ⟨x, (hd false).1 (Or.inl hxu)⟩).trans (hagree false ⟨x, hxu⟩).symm
    · exact (g0i ⟨x, hc.1 (Or.inr hxv)⟩).trans
        ((congrArg (fun y : C => (y : Y)) (rJd ⟨x, Or.inr hxv⟩)).trans
          (congrArg (fun y : t => (y : Y)) (hEq x)))
  exact ⟨H, hH, aas, fzg,
    fun i => H.aH0 (e i) (hds i) (hDt i) (aas i),
    H.aH0 bnd hs.1 ht.1 fzg⟩
end Set
end
section
open Set Filter Topology Geometry
namespace ayp
theorem i3B {a : ℕ → ℝ} {c : ℝ}
    (ha : Qk a) (hc : ∀ n, c < a n) (hlim : Tendsto a atTop (𝓝 c)) :
    (⋃ n, shell (a (n + 1)) (a n)) = {x : Ambient | ‖x‖ ∈ Ioc c (a 0)} := by
  ext x
  change (x ∈ ⋃ n, shell (a (n + 1)) (a n)) ↔ ‖x‖ ∈ Ioc c (a 0)
  conv_rhs => rw [← ha.rH9 hc hlim]
  simp only [mem_iUnion, shell, mem_ofPred_eq]
theorem i3C {a : ℕ → ℝ} {c : ℝ}
    (ha : Qk a) (hlim : Tendsto a atTop (𝓝 c))
    {x : Ambient} (hx : ‖x‖ ∈ Ioo c (a 0)) :
    ∃ J : Finset ℕ, x ∈ interior (⋃ i ∈ J, shell (a (i + 1)) (a i)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (isOpen_Iio.mem_nhds hx.1))
  have hunion : (⋃ i ∈ Finset.range (N + 1), shell (a (i + 1)) (a i)) =
      shell (a (N + 1)) (a 0) := by
    ext p
    change (p ∈ ⋃ i ∈ Finset.range (N + 1), shell (a (i + 1)) (a i)) ↔
      ‖p‖ ∈ Icc (a (N + 1)) (a 0)
    conv_rhs => rw [← ha.nj7 N]
    simp only [mem_iUnion, shell, mem_ofPred_eq]
  refine ⟨Finset.range (N + 1), ?_⟩
  rw [hunion]
  apply mem_interior_iff_mem_nhds.mpr
  have hopen : IsOpen {y : Ambient | ‖y‖ ∈ Ioo (a (N + 1)) (a 0)} :=
    isOpen_Ioo.preimage continuous_norm
  apply Filter.mem_of_superset (hopen.mem_nhds
    ⟨hN (N + 1) (Nat.le_succ N), hx.2⟩)
  exact fun _ hy => ⟨hy.1.le, hy.2.le⟩
theorem niN {a b : ℕ → ℝ}
    (ha : Qk a) (hb : Qk b)
    (e : ∀ n, shell (a (n + 1)) (a n) ≃ₜ shell (b (n + 1)) (b n))
    (he : ∀ n (x : shell (a (n + 1)) (a n)),
      ‖(e n x : Ambient)‖ =
        aJT.aZl (a (n + 1)) (a n) (b (n + 1)) (b n) ‖(x : Ambient)‖)
    (n m : ℕ) (x : shell (a (n + 1)) (a n)) :
    (x : Ambient) ∈ shell (a (m + 1)) (a m) ↔
      (e n x : Ambient) ∈ shell (b (m + 1)) (b m) := by
  have o9 : ‖(x : Ambient)‖ = a n ↔ ‖(e n x : Ambient)‖ = b n := by
    rw [he]
    exact (aJT.rF3 (ha (Nat.lt_succ_self n))
      (hb (Nat.lt_succ_self n))).symm
  have hinner : ‖(x : Ambient)‖ = a (n + 1) ↔
      ‖(e n x : Ambient)‖ = b (n + 1) := by
    rw [he]
    exact (aJT.rF2 (ha (Nat.lt_succ_self n))
      (hb (Nat.lt_succ_self n))).symm
  change ‖(x : Ambient)‖ ∈ Icc (a (m + 1)) (a m) ↔
    ‖(e n x : Ambient)‖ ∈ Icc (b (m + 1)) (b m)
  rw [ha.gZX x.property, hb.gZX (e n x).property,
    o9, hinner]
theorem niO {a b : ℕ → ℝ} (ha : Qk a)
    (e : ∀ n, shell (a (n + 1)) (a n) ≃ₜ shell (b (n + 1)) (b n))
    (hinner : ∀ n (x : shell (a (n + 1)) (a n)), ‖(x : Ambient)‖ = a (n + 1) →
      (e n x : Ambient) = (b (n + 1) / a (n + 1)) • (x : Ambient))
    (o9 : ∀ n (x : shell (a (n + 1)) (a n)), ‖(x : Ambient)‖ = a n →
      (e n x : Ambient) = (b n / a n) • (x : Ambient))
    (n m : ℕ) (x : Ambient) (hn : x ∈ shell (a (n + 1)) (a n))
    (hm : x ∈ shell (a (m + 1)) (a m)) :
    (e n ⟨x, hn⟩ : Ambient) = e m ⟨x, hm⟩ := by
  rcases (ha.gZX hn).mp hm with heq | ⟨hi, hr⟩ | ⟨hi, hr⟩
  · subst m
    rfl
  · have hr' : ‖x‖ = a (m + 1) := hr.trans (congrArg a hi).symm
    rw [o9 n ⟨x, hn⟩ hr, hinner m ⟨x, hm⟩ hr']
    change (b n / a n) • x = (b (m + 1) / a (m + 1)) • x
    rw [hi]
  · have hr' : ‖x‖ = a m := hr.trans (congrArg a hi)
    rw [hinner n ⟨x, hn⟩ hr, o9 m ⟨x, hm⟩ hr']
    change (b (n + 1) / a (n + 1)) • x = (b m / a m) • x
    rw [hi]
theorem niP {a b : ℕ → ℝ} {c d : ℝ}
    (ha : Qk a) (hb : Qk b) (hc : ∀ n, c < a n) (hd : ∀ n, d < b n)
    (e : ∀ n, shell (a (n + 1)) (a n) ≃ₜ shell (b (n + 1)) (b n))
    (he : ∀ n (x : shell (a (n + 1)) (a n)),
      ‖(e n x : Ambient)‖ =
        aJT.aZl (a (n + 1)) (a n) (b (n + 1)) (b n) ‖(x : Ambient)‖)
    (n : ℕ) (x : shell (a (n + 1)) (a n)) :
    ‖(x : Ambient)‖ ∈ Ioo c (a 0) ↔ ‖(e n x : Ambient)‖ ∈ Ioo d (b 0) := by
  have hlo : c < ‖(x : Ambient)‖ := (hc (n + 1)).trans_le x.property.1
  have hhi : d < ‖(e n x : Ambient)‖ := (hd (n + 1)).trans_le (e n x).property.1
  by_cases hn : n = 0
  · subst n
    have hmono := aJT.f72
      (ha (Nat.lt_succ_self 0)) (hb (Nat.lt_succ_self 0))
    have j6 := (aJT.eg7
      (c := b 1) (d := b 0) (ha (Nat.lt_succ_self 0))).2
    constructor
    · intro hx
      refine ⟨hhi, ?_⟩
      calc
        ‖(e 0 x : Ambient)‖ =
            aJT.aZl (a 1) (a 0) (b 1) (b 0) ‖(x : Ambient)‖ := he 0 x
        _ < aJT.aZl (a 1) (a 0) (b 1) (b 0) (a 0) := hmono hx.2
        _ = b 0 := j6
    · intro hx
      refine ⟨hlo, ?_⟩
      apply hmono.lt_iff_lt.mp
      calc
        aJT.aZl (a 1) (a 0) (b 1) (b 0) ‖(x : Ambient)‖ =
            ‖(e 0 x : Ambient)‖ := (he 0 x).symm
        _ < b 0 := hx.2
        _ = aJT.aZl (a 1) (a 0) (b 1) (b 0) (a 0) := j6.symm
  · exact iff_of_true
      ⟨hlo, x.property.2.trans_lt (ha (Nat.pos_of_ne_zero hn))⟩
      ⟨hhi, (e n x).property.2.trans_lt (hb (Nat.pos_of_ne_zero hn))⟩
theorem niL {a b : ℕ → ℝ} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : Qk a) (hb : Qk b)
    (habove : ∀ n, c < a n) (ekk : ∀ n, d < b n)
    (bEX : Tendsto a atTop (𝓝 c)) (c90 : Tendsto b atTop (𝓝 d)) :
    ∃ H : Qb Ambient Ambient,
      H.source = {x | ‖x‖ ∈ Ioo c (a 0)} ∧
      H.target = {y | ‖y‖ ∈ Ioo d (b 0)} ∧
      H ∈ jz Ambient ∧
      ∀ n (x : Ambient), x ∈ shell (a (n + 1)) (a n) →
        ‖H x‖ = aJT.aZl (a (n + 1)) (a n) (b (n + 1)) (b n) ‖x‖ ∧
        (a (n + 1) = b (n + 1) → a n = b n → H x = x) := by
  have hex (n : ℕ) := niM
    (hc.trans_lt (habove (n + 1))) (ha (Nat.lt_succ_self n))
    (hd.trans_lt (ekk (n + 1))) (hb (Nat.lt_succ_self n))
  choose e he z4 nT using hex
  have aao := fun n x => (z4 n x).1
  let U : Set Ambient := {x | ‖x‖ ∈ Ioo c (a 0)}
  let V : Set Ambient := {x | ‖x‖ ∈ Ioo d (b 0)}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hV : IsOpen V := isOpen_Ioo.preimage continuous_norm
  have hUS : U ⊆ ⋃ n, shell (a (n + 1)) (a n) := by
    rw [i3B ha habove bEX]
    exact fun _ hx => ⟨hx.1, hx.2.le⟩
  have hVT : V ⊆ ⋃ n, shell (b (n + 1)) (b n) := by
    rw [i3B hb ekk c90]
    exact fun _ hy => ⟨hy.1, hy.2.le⟩
  obtain ⟨H, hHS, hHT, hPL, _, anh, _⟩ :=
    Homeomorph.rFK
      (fun n => shell (a (n + 1)) (a n)) (fun n => shell (b (n + 1)) (b n)) e he
      (niN ha hb e aao)
      (niO ha e (fun n x => (z4 n x).2.1)
        (fun n x => (z4 n x).2.2)) U V hU hV hUS hVT
      (niP ha hb habove ekk e aao)
      (fun _ hx => i3C ha bEX hx)
      (fun _ hy => i3C hb c90 hy)
  refine ⟨H, hHS, hHT, ?_, ?_⟩
  · apply (amL H).mpr
    rw [hHS]
    exact hPL
  · intro n x hx
    exact ⟨(congrArg norm (anh n ⟨x, hx⟩)).trans (z4 n ⟨x, hx⟩).1,
      fun hl hu => (anh n ⟨x, hx⟩).trans (nT n hl hu ⟨x, hx⟩)⟩
end ayp
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Nontrivial F] [Qe E]
  {ι κ : Type*} [Finite ι] [Nonempty ι] [Finite κ]
theorem n9.gTn
    {K : SimplicialComplex ℝ E} {f : E → F}
    (hf : K.n9 f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (ab8 : K.jZ p = K)
    (hfp : f p = 0) (hint : (0 : F) ∈ interior (f '' K.space))
    (c : F ≃L[ℝ] (ι → ℝ)) (A : κ → F →ₗ[ℝ] ℝ)
    (mo : ∃ v : F, ∀ j, 0 < A j v) :
    c8 F (K.space ∩ {x | ∀ j, 0 ≤ A j (f x)})
      {x | x ∈ K.space ∧ (∀ j, 0 ≤ A j (f x)) ∧
        (x ∈ (K.link p).space ∨ ∃ j, A j (f x) = 0)} := by
  classical
  let J := hf.afc hinj
  have hJ : J.faces.Finite := hf.apx hinj hK
  have hJs : J.space = f '' K.space := hf.akX hinj
  have bpr : (J.jZ 0).space = J.space := by
    have h := hf.df7 hinj hp
    change (J.jZ (f p)).space = f '' (K.jZ p).space at h
    simpa only [hfp, ab8, ← hJs] using h
  have a2e : (J.link 0).space = f '' (K.link p).space := by
    have h := hf.blI hinj hp
    change (J.link (f p)).space = f '' (K.link p).space at h
    simpa only [hfp] using h
  have hzJ : (0 : F) ∈ J.vertices := by
    rw [hf.aTS hinj]
    exact ⟨p, hp, hfp⟩
  have hball := J.acJd hJ hzJ
    (hJs.symm ▸ hint) c A mo
  rw [bpr] at hball
  let Q : Set F := {x | ∀ j, 0 ≤ A j x}
  let T := J.space ∩ Q
  let g : F → E := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  have wL (x : F) (hx : x ∈ J.space) : g x ∈ K.space ∧ f (g x) = x := by
    obtain ⟨y, hy, rfl⟩ := hJs.subset hx
    rw [hleft hy]
    exact ⟨hy, rfl⟩
  have hg : fF g J.space :=
    (hf.f70 hinj).afb hJ
  have hginj : InjOn g J.space := by
    intro x hx y hy hxy
    exact (wL x hx).2.symm.trans ((congrArg f hxy).trans (wL y hy).2)
  have hsource : g '' (J.space ∩ {x | ∀ j, 0 ≤ A j x}) =
      K.space ∩ {x | ∀ j, 0 ≤ A j (f x)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(wL y hy.1).1, ?_⟩
      intro j
      rw [(wL y hy.1).2]
      exact hy.2 j
    · intro hx
      refine ⟨f x, ⟨hJs.symm.subset (mem_image_of_mem f hx.1), hx.2⟩, hleft hx.1⟩
  have bc1 : (K.link p).space ⊆ K.space :=
    zV (fun _ hs => hs.1)
  have lW : g '' {x | x ∈ J.space ∧ (∀ j, 0 ≤ A j x) ∧
      (x ∈ (J.link 0).space ∨ ∃ j, A j x = 0)} =
      {x | x ∈ K.space ∧ (∀ j, 0 ≤ A j (f x)) ∧
        (x ∈ (K.link p).space ∨ ∃ j, A j (f x) = 0)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hgy := wL y hy.1
      refine ⟨hgy.1, ?_, ?_⟩
      · intro j
        simpa only [hgy.2] using hy.2.1 j
      · rcases hy.2.2 with gZW | ⟨j, hj⟩
        · obtain ⟨z, hz, hzy⟩ := a2e.subset gZW
          left
          rw [← hzy, hleft (bc1 hz)]
          exact hz
        · exact Or.inr ⟨j, by simpa only [hgy.2] using hj⟩
    · rintro ⟨hxK, hxQ, hxr⟩
      refine ⟨f x, ⟨hJs.symm.subset (mem_image_of_mem f hxK), hxQ, ?_⟩, hleft hxK⟩
      rcases hxr with dtq | f9G
      · exact Or.inl (a2e.symm.subset (mem_image_of_mem f dtq))
      · exact Or.inr f9G
  have akj := hball.aqT hg (show T ⊆ J.space from inter_subset_left) hginj
  simpa only [hsource, lW] using akj
end Geometry.SimplicialComplex
end
section
open Set Geometry alF
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abR4
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ K.faces) (hcard : ∀ j, (s j).card = 3)
    (a p : Bool → E)
    (ha : ∀ j, a j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (hp : ∀ j, p j ∈ intrinsicInterior ℝ (convexHull ℝ (s j : Set E)))
    (f : Bool → ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E) (hfzero : ∀ j, f j 0 = a j)
    {R : ℝ} (hR : 0 < R)
    (awY : ∀ j x, x ∈ box R → (f j x ∈ K.space ↔ x.2 = 0))
    (L : Bool → E ≃L[ℝ] ((ℝ × ℝ) × ℝ))
    (bRR : ∀ j x, (L j (f j x)).2 = x.2)
    (A : E →ₗ[ℝ] ℝ) (hA : A ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (ju : ∀ j x, (L j x).1.1 = A x)
    (bJQ : ∀ j x, A (f j x) = x.1.1)
    {d : Set E} (hd : c8 (ℝ × ℝ) d (K.space ∩ {x | A x = 0}))
    (aiW : d ⊆ {x | A x = 0})
    (as2 : ∀ j x, x ∈ box R → x.1.1 = 0 → (f j x ∈ d ↔ 0 ≤ x.2))
    {C : Set E} (H : Finset (E →ₗ[ℝ] ℝ)) (hC : C = {x | ∀ B ∈ H, B x ≤ 1})
    (hpC : ∀ j, p j ∈ frontier C) (hpne : p false ≠ p true)
    (σ : Bool → ℝ) (hσ : ∀ j, σ j ≠ 0)
    (hLp : ∀ j, L j (p j) = ((0, σ j), 0))
    (D : Set ((ℝ × ℝ) × ℝ)) (V : Bool → Set ((ℝ × ℝ) × ℝ))
    (hV : ∀ j, IsOpen (V j)) (hpV : ∀ j, L j (p j) ∈ V j)
    (fyL : Disjoint (V false) (V true))
    (cW : ∀ j, frontier D ∩ V j = (L j '' frontier C) ∩ V j)
    (ε : Bool → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ (ψ : Bool → (ℝ × ℝ) → E) (r : Bool → ℝ)
      (O : Bool → Set E) (δ : Bool → ℝ),
      (∀ j, Qj (ψ j) ∧ Function.Injective (ψ j) ∧ ψ j 0 = p j ∧
        r j ∈ Ioo 0 (ε j) ∧ fF (ψ j) (base (r j)) ∧
        ψ j '' base (r j) ⊆ frontier C ∧
        (∀ x, A (ψ j x) = x.1) ∧
        (∀ x, (L j (ψ j x)).1.1 = x.1) ∧
        (∀ x, (L j (ψ j x)).2 = x.2) ∧
        IsOpen (O j) ∧ p j ∈ O j ∧ frontier C ∩ O j ⊆ ψ j '' base (r j) ∧
        0 < δ j ∧ δ j ≤ R ∧
        (∀ z : ℝ, |z| ≤ δ j → (ψ j (0, z) ∈ d ↔ 0 ≤ z)) ∧
        ∀ i : Bool × Bool,
          cjn (ψ j) (frontier C) K.space
            (frontier C ∩ (K.space ∪ {x | A x = 0})) (p j) (p (!j)) A
            (if i.1 then -r j else r j) (if i.2 then -r j else r j)) ∧
      (∀ j, L j '' (ψ j '' base (r j)) ⊆ frontier D) ∧
      Disjoint (ψ false '' base (r false)) (ψ true '' base (r true)) ∧
      Disjoint (L false '' (ψ false '' base (r false)))
        (L true '' (ψ true '' base (r true))) := by
  classical
  have btA (j : Bool) : ∃ U : Set E, IsOpen U ∧ p j ∈ U ∧
      ∀ x ∈ U, x ∈ K.space ↔ (L j x).2 = 0 := by
    have adH := K.rG6
      hK hbound (hs j) (hcard j) (ha j) (f j) (hfzero j) hR
      (awY j) (L j) (bRR j)
    obtain ⟨U, hU, hpU, hKU⟩ :=
      K.fta hK hbound (hs j) (hcard j) (hp j)
    refine ⟨U, hU, hpU, ?_⟩
    intro x hx
    exact (show x ∈ K.space ↔ x ∈ affineSpan ℝ (s j : Set E) from
      ⟨fun h => (hKU.subset ⟨h, hx⟩).1,
        fun h => (hKU.symm.subset ⟨h, hx⟩).1⟩).trans (adH x)
  choose U hU hpU hKU using btA
  obtain ⟨θ, ψ, W, r, amm, _, htarget, _, hdis, bc2, _⟩ :=
    acLc H hC L A ju p hpC hpne σ hσ hLp
      U hU hpU hKU D V hV hpV fyL cW ε hε
  have alI (j : Bool) : ∃ (O : Set E) (δ : ℝ),
      Qj (ψ j) ∧ Function.Injective (ψ j) ∧ ψ j 0 = p j ∧
      r j ∈ Ioo 0 (ε j) ∧ fF (ψ j) (base (r j)) ∧
      ψ j '' base (r j) ⊆ frontier C ∧
      (∀ x, A (ψ j x) = x.1) ∧
      (∀ x, (L j (ψ j x)).1.1 = x.1) ∧
      (∀ x, (L j (ψ j x)).2 = x.2) ∧
      IsOpen O ∧ p j ∈ O ∧ frontier C ∩ O ⊆ ψ j '' base (r j) ∧
      0 < δ ∧ δ ≤ R ∧
      (∀ z : ℝ, |z| ≤ δ → (ψ j (0, z) ∈ d ↔ 0 ≤ z)) ∧
      ∀ i : Bool × Bool,
        cjn (ψ j) (frontier C) K.space
          (frontier C ∩ (K.space ∪ {x | A x = 0})) (p j) (p (!j)) A
          (if i.1 then -r j else r j) (if i.2 then -r j else r j) := by
    obtain ⟨_, _, hψ, hinj, aV4, _, _, _, _, hr, hPL, hbase,
      aae, dJW, _, _, _, ⟨O, hO, hpO, bUS⟩, afR⟩ := amm j
    have fO (x : ℝ × ℝ) : (L j (ψ j x)).1.1 = x.1 :=
      congrArg (fun y : (ℝ × ℝ) × ℝ => y.1.1) (aae x)
    have hlast (x : ℝ × ℝ) : (L j (ψ j x)).2 = x.2 :=
      congrArg (fun y : (ℝ × ℝ) × ℝ => y.2) (aae x)
    obtain ⟨δ, hδ, hδR, kH⟩ :=
      K.acLd hK hbound (hs j) (hcard j) (ha j) (hp j)
        (f j) (hfzero j) hR (awY j) (L j) (bRR j)
        (ψ j) hψ aV4 hlast A hA hdim (bJQ j) dJW hd aiW (as2 j)
    refine ⟨O, δ, hψ, hinj, aV4, hr, hPL,
      fun x hx => (hbase hx).1, dJW, fO, hlast,
      hO, hpO, bUS, hδ, hδR, kH, ?_⟩
    intro i
    have hnonzero (k : Bool) : (if k then -r j else r j) ≠ 0 := by
      cases k
      · exact hr.1.ne'
      · exact neg_ne_zero.mpr hr.1.ne'
    have habs (k : Bool) : |if k then -r j else r j| ≤ r j := by
      cases k <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_neg,
        abs_of_pos hr.1, le_refl]
    exact afR _ _ (hnonzero i.1) (hnonzero i.2) (habs i.1) (habs i.2)
  choose O δ alI using alI
  exact ⟨ψ, r, O, δ, alI, fun j x hx => (htarget j hx).1, hdis, bc2⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acYP
    {B T d b U R : Set E} {upper : E → ℝ} (j4 : ∀ x ∈ B, 0 ≤ upper x)
    (du3 : fF upper B)
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hd : c8 (ℝ × ℝ) d b) (aiW : d ⊆ {x | A x = 0})
    (q : b) (hqB : (q : E) ∈ B) (ajO : upper q = 0)
    (hpos : ∀ x ∈ B, x ≠ q → 0 < upper x)
    (hcap : d ∩ T = b) (v : E) (hv : A.linear v = 1)
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite)
    (hQd : d ∩ Q.space ⊆ {(q : E)})
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (aFu : R ∩ {x | A x = 0} ⊆ {(q : E)})
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hU : IsOpen U) (hdU : d ⊆ U) :
    ∃ r : E → ℝ, fF r d ∧
      (∀ x ∈ d, r x ∈ Icc 0 2 ∧ (r x = 0 ↔ x = q)) ∧
      (∃ p ∈ b, r p = 2 ∧ ∀ x ∈ d, r x = 2 ↔ x = p) ∧
      (∀ x ∈ d,
        (0 < r x → x ∈ closure (d ∩ {y | r y < r x})) ∧
          (r x < 2 → x ∈ closure (d ∩ {y | r x < r y}))) ∧
      (∀ a : ℝ, a ∈ Ioo 0 2 →
        c8 ℝ (b ∩ {x | r x ≤ a}) (b ∩ {x | r x = a})) ∧
      (∀ a : ℝ, a ∈ Ioo 0 2 →
        c8 ℝ (b ∩ {x | a ≤ r x}) (b ∩ {x | r x = a})) ∧
      ∃ g : E → ℝ, fF g T ∧ (∀ x, 0 ≤ g x) ∧
        EqOn g r d ∧ (∀ x ∈ Q.space, g x = 0) ∧ (∀ x ∈ R, g x = 0) ∧
        (∀ x, x ∉ U → g x = 0) ∧
        (∀ x (hx : x ∈ B), g (C ⟨(x, upper x), hx, j4 x hx, le_rfl⟩) = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ H : Icc (-ε) ε → E ≃ₜ E,
          (∀ (t : Icc (-ε) ε) (L : SimplicialComplex ℝ E), L.faces.Finite →
            fF (H t : E → E) L.space) ∧
          Qj (fun p : Icc (-ε) ε × E => H p.1 p.2) ∧
          Qj (fun p : Icc (-ε) ε × E => (H p.1).symm p.2) ∧
          (∀ (t : Icc (-ε) ε) (x : E), H t x = x + ((t : ℝ) * g x) • v) ∧
          ∀ t : Icc (-ε) ε,
            (∀ x ∈ R, H t x = x) ∧
            fF (H t : E → E) d ∧
            fF (H t : E → E) T ∧
            c8 (ℝ × ℝ) (H t '' d) (H t '' b) ∧
            ((t : ℝ) ≠ 0 → ∀ a : ℝ, a ∈ Ioo 0 2 →
              c8 ℝ ((H t '' d) ∩ {x | A x = (t : ℝ) * a})
                ((H t '' b) ∩ {x | A x = (t : ℝ) * a})) ∧
            (∀ c : ℝ, ((H t '' d) ∩ {x | A x = c}) ∩
                ((H t '' T) ∩ {x | A x = c}) = (H t '' b) ∩ {x | A x = c}) ∧
            ∀ c : ℝ,
              ∃ L : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)} ≃ₜ
                  ((H t '' T) ∩ {x | A x = c} : Set E), L.f8 ∧
                (∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                  (L x : E) ∈ R ↔ upper x = c) ∧
                ∀ x : {x : E | x ∈ B ∧ c ∈ Icc ((t : ℝ) * g x) (upper x)},
                  ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
                    (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H t (C p) ∧
                    ((t : ℝ) * g x = c ↔ (p : E × ℝ).2 = 0) ∧
                    (upper x = c ↔ (p : E × ℝ).2 = upper x) := by
  obtain ⟨W, hW, hWs⟩ := Q.a8k J hQ hJ
  have hWd : d ∩ W.space ⊆ {(q : E)} := by
    intro x hx
    rcases hWs.subset hx.2 with hxQ | hxJ
    · exact hQd ⟨hx.1, hxQ⟩
    · exact aFu ⟨hJR.subset hxJ, aiW hx.1⟩
  obtain ⟨r, hr, hmin, hmax, ajv, aQe, fzl, g, hgT, hgn, hgr, hgW, hgU, hgtop,
      ε, hε, H, ahv, hc, hci, oA, hall⟩ :=
    hC.acYM j4 du3
      A ju acR hd aiW q hqB ajO hpos hcap v hv W hW hWd hU hdU
  have hgR (x : E) (hx : x ∈ R) : g x = 0 :=
    hgW x (hWs.symm.subset (Or.inr (hJR.symm.subset hx)))
  have hfix (t : Icc (-ε) ε) (x : E) (hx : x ∈ R) : H t x = x := by
    rw [oA, hgR x hx, mul_zero, zero_smul, add_zero]
  refine ⟨r, hr, hmin, hmax, ajv, aQe, fzl, g, hgT, hgn, hgr,
    fun x hx => hgW x (hWs.symm.subset (Or.inl hx)), hgR, hgU, hgtop,
    ε, hε, H, ahv, hc, hci, oA, fun t => ?_⟩
  obtain ⟨hHd, hHT, hball, eky, hinter, ao2⟩ := hall t
  refine ⟨hfix t, hHd, hHT, hball, eky, hinter, fun c => ?_⟩
  obtain ⟨L, hL, hLp⟩ := ao2 c
  refine ⟨L, hL, ?_, hLp⟩
  intro x
  obtain ⟨p, aVK, anH, _, jw⟩ := hLp x
  have hmem : H t (C p) ∈ R ↔ (C p : E) ∈ R := by
    constructor
    · intro hx
      have heq : H t (C p) = C p := (H t).injective (hfix t _ hx)
      exact heq ▸ hx
    · intro hx
      rwa [hfix t _ hx]
  rw [anH, hmem, aVp, aVK]
  exact jw.symm
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acRL
    {B T d b : Set E} {upper g r : E → ℝ}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (A : E →ᵃ[ℝ] ℝ) (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ T = b)
    (H : E ≃ₜ E) {t a : ℝ} (ht : 0 < t)
    (hgr : EqOn g r d) (bqD : ∀ x ∈ d, A (H x) = t * r x)
    (tW : ∀ x ∈ b, a ≤ r x → t * a < upper x)
    (cIB : c8 ℝ (b ∩ {x | r x ≤ a}) (b ∩ {x | r x = a}))
    (cIC : c8 ℝ (b ∩ {x | a ≤ r x}) (b ∩ {x | r x = a}))
    (oT : c8 ℝ (b ∩ {x | t * a ≤ upper x})
      (b ∩ {x | upper x = t * a}))
    (acRM : c8 ℝ ((H '' d) ∩ {x | A x = t * a})
      ((H '' b) ∩ {x | A x = t * a}))
    {L : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = t * a} : Set E)} (hL : L.f8)
    (hLp : ∀ x : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (t * g x = t * a ↔ (p : E × ℝ).2 = 0) ∧
        (upper x = t * a ↔ (p : E × ℝ).2 = upper x)) :
    ∃ f : E → E, (∀ x, (L x : E) = f x) ∧
      fF f ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}) ∧
      c8 ℝ
        (((H '' d) ∩ {x | A x = t * a}) ∪
          f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}))
        (f '' (b ∩ {x | upper x = t * a})) ∧
      ∀ x ∈ b ∩ {x | r x = a}, f x = H x := by
  obtain ⟨f, hf, aeh⟩ := hL
  have hbd : b ⊆ d := hcap.symm.subset.trans inter_subset_left
  have hbT : b ⊆ T := hcap.symm.subset.trans inter_subset_right
  have hbB : b ⊆ B := by
    intro x hx
    let p := C.symm ⟨x, hbT hx⟩
    have hCp : (C p : E) = x := congrArg Subtype.val (C.apply_symm_apply _)
    have hp0 : (p : E × ℝ).2 = 0 :=
      (ju p).symm.trans ((congrArg A hCp).trans (aiW (hbd hx)))
    have hpx : (p : E × ℝ).1 = x := (acR p hp0).symm.trans hCp
    exact hpx ▸ p.property.1
  let J : Set E := (b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}
  have hJS : J ⊆ {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)} := by
    intro x hx
    refine ⟨hbB hx.1.1, ?_, hx.2⟩
    rw [hgr (hbd hx.1.1)]
    exact mul_le_mul_of_nonneg_left hx.1.2 ht.le
  obtain ⟨_, hinter, o9⟩ := i4z tW
  have hqJ : b ∩ {x | r x = a} ⊆ J := hinter.symm.subset.trans inter_subset_right
  have acRN := cIB
  have acRO := oT
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := acRN
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨N, hN, hNs, _⟩, _⟩, _⟩ := acRO
  obtain ⟨P, hP, hPs⟩ := K.a2f N hK hN
  have hPJ : P.space = J := by
    rw [hPs, hKs, hNs]
    ext x
    change ((x ∈ b ∧ r x ≤ a) ∧ x ∈ b ∧ t * a ≤ upper x) ↔
      (x ∈ b ∧ r x ≤ a) ∧ t * a ≤ upper x
    tauto
  have hfJ : fF f J := by
    rw [← hPJ]
    exact hf.restrict P hP (hPJ.subset.trans hJS)
  have hinj : InjOn f J := by
    intro x hx y hy hxy
    have heq : L ⟨x, hJS hx⟩ = L ⟨y, hJS hy⟩ := by
      apply Subtype.ext
      simpa only [aeh] using hxy
    exact congrArg Subtype.val (L.injective heq)
  have nW (x : E) (hx : x ∈ b ∩ {x | r x = a}) : f x = H x := by
    obtain ⟨p, aVK, anH, dvN, _⟩ := hLp ⟨x, hJS (hqJ hx)⟩
    have hzero : (p : E × ℝ).2 = 0 := dvN.mp (by rw [hgr (hbd hx.1), hx.2])
    have hCp : (C p : E) = x := (acR p hzero).trans aVK
    exact (aeh _).symm.trans (anH.trans (congrArg H hCp))
  have hinc (x : E) (hx : x ∈ J) : f x ∈ H '' d ↔ r x = a := by
    constructor
    · rintro ⟨y, hy, hyf⟩
      obtain ⟨p, _, anH, dvN, _⟩ := hLp ⟨x, hJS hx⟩
      have hCp : (C p : E) = y :=
        H.injective (anH.symm.trans ((aeh _).trans hyf.symm))
      have hp0 : (p : E × ℝ).2 = 0 :=
        (ju p).symm.trans ((congrArg A hCp).trans (aiW hy))
      have hmul := dvN.mpr hp0
      rw [hgr (hbd hx.1.1)] at hmul
      exact mul_left_cancel₀ ht.ne' hmul
    · intro hxa
      rw [nW x ⟨hx.1.1, hxa⟩]
      exact mem_image_of_mem H (hbd hx.1.1)
  have fq : f '' (b ∩ {x | r x = a}) = (H '' b) ∩ {x | A x = t * a} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [nW x hx]
      exact ⟨mem_image_of_mem H hx.1, (bqD x (hbd hx.1)).trans
        (congrArg (t * ·) hx.2)⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxa⟩
      have oW : r x = a :=
        mul_left_cancel₀ ht.ne' ((bqD x (hbd hx)).symm.trans hxa)
      exact ⟨x, ⟨hx, oW⟩, nW x ⟨hx, oW⟩⟩
  have gRp : c8 ℝ ((H '' d) ∩ {x | A x = t * a})
      (f '' (b ∩ {x | r x = a})) := fq.symm ▸ acRM
  have aDG : ((H '' d) ∩ {x | A x = t * a}) ∩ f '' J =
      f '' (b ∩ {x | r x = a}) := by
    ext y
    constructor
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hx.1.1, (hinc x hx).mp hy.1⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨gRp.1 (mem_image_of_mem f hx), mem_image_of_mem f (hqJ hx)⟩
  exact ⟨f, aeh, hfJ,
    oT.acRP cIC tW hfJ hinj gRp aDG, nW⟩
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acRu
    {B T d b k R s₀ s₁ : Set E} {upper g r : E → ℝ} {q : E}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ T = b)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hs₀ : c8 (ℝ × ℝ) s₀ b) (hs₁ : IsClosed s₁)
    (hcover : T ⊆ s₀ ∪ s₁) (hinter : s₀ ∩ s₁ ⊆ b)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ b → (C p : E) ∈ s₀)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    (hB : B = b ∪ k) (ayF : b ∩ k ⊆ {q}) (ajO : upper q = 0)
    (hgr : EqOn g r b) (hgk : ∀ x ∈ k, g x = 0)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKk : K.space = k)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    {t a : ℝ} (ht : 0 < t) (hc : 0 < t * a)
    (tW : ∀ x ∈ b, a ≤ r x → t * a < upper x)
    (oT : c8 ℝ (b ∩ {x | t * a ≤ upper x})
      (b ∩ {x | upper x = t * a}))
    {L : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = t * a} : Set E)} (hL : L.f8)
    (cjF : ∀ x : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)},
      (L x : E) ∈ R ↔ upper x = t * a)
    (hLp : ∀ x : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (t * g x = t * a ↔ (p : E × ℝ).2 = 0) ∧
        (upper x = t * a ↔ (p : E × ℝ).2 = upper x))
    {f : E → E} (aeh : ∀ x, (L x : E) = f x)
    (hball : c8 ℝ
      (((H '' d) ∩ {x | A x = t * a}) ∪
        f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}))
      (f '' (b ∩ {x | upper x = t * a})))
    (i4v : (((H '' d) ∩ {x | A x = t * a}) ∪
        f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x})) ∩ R =
      f '' (b ∩ {x | upper x = t * a})) :
    ∃ G : (((T ∩ s₀) ∪ (R ∩ s₀)) ∩ {x | A x = t * a} : Set E) ≃ₜ
        (((H '' (d ∪ (T ∩ s₀))) ∪ (R ∩ s₀)) ∩ {x | A x = t * a} : Set E),
      G.f8 ∧ ∀ x : ((R ∩ s₀) ∩ {x | A x = t * a} : Set E),
        (G ⟨x, ⟨Or.inr x.property.1, x.property.2⟩⟩ : E) = x := by
  obtain ⟨F, hF, hFR, i4w, dJt⟩ :=
    hC.acRv A ju acR aiW hcap
      aVp H hfix hB ayF ajO hgr hgk K hK hKk J hJ hJR ht hc
      tW oT hL cjF hLp aeh hball i4v
  have hfp (x : {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)}) :
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ f x = H (C p) := by
    obtain ⟨p, hbase, hval, _, _⟩ := hLp x
    exact ⟨p, hbase, (aeh x).symm.trans hval⟩
  have hjS : (b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x} ⊆
      {x : E | x ∈ B ∧ t * a ∈ Icc (t * g x) (upper x)} := by
    intro x hx
    refine ⟨hB.symm.subset (Or.inl hx.1.1), ?_, hx.2⟩
    rw [hgr hx.1.1]
    exact mul_le_mul_of_nonneg_left hx.1.2 ht.le
  have acRw : ((H '' d) ∩ {x | A x = t * a}) ∪
      f '' ((b ∩ {x | r x ≤ a}) ∩ {x | t * a ≤ upper x}) ⊆ H '' (s₀ ∪ d) := by
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact image_mono subset_union_right hy.1
    · obtain ⟨p, hbase, hval⟩ := hfp ⟨x, hjS hx⟩
      refine ⟨C p, Or.inl (aeG p (hbase.symm ▸ hx.1.1)), hval.symm⟩
  have hmem := C.rJE ju acR aiW hcap
    hs₀.isCompact.isClosed hs₁ hcover hinter
    (fun _ hx => aiW (hcap.symm.subset hx).1) aeG H hfix
    hB ayF ajO hgk hc f hfp F hFR
    (fun p hpb hpz => acRw (i4w p hpb hpz)) dJt
  have hcopy := hs₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨N, hN, hNs, _⟩, _⟩, _⟩ := hcopy
  exact hF.rJF H hfix aiW hc.ne' hmem hFR N hN hNs
end Homeomorph
end
section
open Set Filter Topology Geometry
namespace aJT
theorem niL {a b : ℕ → ℝ} {c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : Qk a) (hb : Qk b)
    (habove : ∀ n, c < a n) (ekk : ∀ n, d < b n)
    (bEX : Tendsto a atTop (𝓝 c)) (c90 : Tendsto b atTop (𝓝 d)) :
    ∃ H : Qb (ℝ × ℝ) (ℝ × ℝ),
      H.source = {x | ‖x‖ ∈ Ioo c (a 0)} ∧
      H.target = {y | ‖y‖ ∈ Ioo d (b 0)} ∧
      H ∈ jz (ℝ × ℝ) ∧
      ∀ n (x : ℝ × ℝ), x ∈ shell (a (n + 1)) (a n) →
        ‖H x‖ = aZl (a (n + 1)) (a n) (b (n + 1)) (b n) ‖x‖ ∧
        (a (n + 1) = b (n + 1) → a n = b n → H x = x) := by
  have hex (n : ℕ) := niM
    (hc.trans_lt (habove (n + 1))) (ha (Nat.lt_succ_self n))
    (hd.trans_lt (ekk (n + 1))) (hb (Nat.lt_succ_self n))
  choose e he z4 nT using hex
  have aao := fun n x => (z4 n x).1
  have adq := niN ha hb e aao
  have hagree := niO ha e (fun n x => (z4 n x).2.1)
    (fun n x => (z4 n x).2.2)
  let U : Set (ℝ × ℝ) := {x | ‖x‖ ∈ Ioo c (a 0)}
  let V : Set (ℝ × ℝ) := {y | ‖y‖ ∈ Ioo d (b 0)}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_norm
  have hV : IsOpen V := isOpen_Ioo.preimage continuous_norm
  have hUS : U ⊆ ⋃ n, shell (a (n + 1)) (a n) := by
    rw [i3B ha habove bEX]
    exact fun _ hx => ⟨hx.1, hx.2.le⟩
  have hVT : V ⊆ ⋃ n, shell (b (n + 1)) (b n) := by
    rw [i3B hb ekk c90]
    exact fun _ hy => ⟨hy.1, hy.2.le⟩
  obtain ⟨H, hHS, hHT, hPL, _, anh, _⟩ :=
    Homeomorph.rFK
      (fun n => shell (a (n + 1)) (a n)) (fun n => shell (b (n + 1)) (b n))
      e he adq hagree U V hU hV hUS hVT
      (niP ha hb habove ekk e aao)
      (fun _ hx => i3C ha bEX hx)
      (fun _ hy => i3C hb c90 hy)
  refine ⟨H, hHS, hHT, ?_, ?_⟩
  · apply (amL H).mpr
    rw [hHS]
    exact hPL
  · intro n x hx
    refine ⟨(congrArg norm (anh n ⟨x, hx⟩)).trans (z4 n ⟨x, hx⟩).1, ?_⟩
    intro hl hu
    exact (anh n ⟨x, hx⟩).trans (nT n hl hu ⟨x, hx⟩)
end aJT
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.aayi
    {s q w W : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a ∈ q) (hb : b ∈ q)
    (kZ : w \ {a, b} ⊆ s \ q)
    (bwM : W \ {a, b} ⊆ s \ q)
    (e : w ≃ₜ W) (he : e.f8)
    (hfix : ∀ x : w, (x : E) ∈ ({a, b} : Set E) → (e x : E) = x) :
    ∃ H : s ≃ₜ s, H.f8 ∧
      (∀ (x : w) (hx : (x : E) ∈ s), (H ⟨x, hx⟩ : E) = e x) ∧
      (∀ x : s, (x : E) ∈ q → H x = x) ∧
      ∀ x : s, (x : E) ∈ w ↔ (H x : E) ∈ W := by
  obtain ⟨u, v, hu, hv, huv, gRI⟩ := hs.b3g ha hb hab
  have huq : u ⊆ q := subset_union_left.trans huv.subset
  have huw : u ∩ w = ({a, b} : Set E) := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (kZ ⟨hx.2, hn⟩).2 (huq hx.1)
    · exact fun x hx => ⟨hu.1 hx, hw.1 hx⟩
  have huW : u ∩ W = ({a, b} : Set E) := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (bwM ⟨hx.2, hn⟩).2 (huq hx.1)
    · exact fun x hx => ⟨hu.1 hx, hW.1 hx⟩
  obtain ⟨d, c, hd, _, hdc, _, _, _⟩ :=
    hs.ciP hu hv hw hab gRI.subset huv kZ
  obtain ⟨D, C, hD, _, hDC, _, _, _⟩ :=
    hs.ciP hu hv hW hab gRI.subset huv bwM
  have hds : d ⊆ s := subset_union_left.trans hdc.subset
  have hDs : D ⊆ s := subset_union_left.trans hDC.subset
  have hid {t r : Set E} (ht : c8 ℝ t r) :
      fF (id : E → E) t := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKt, _⟩, _⟩, _⟩ := ht
    exact ⟨K, hK, hKt, K.wY (ContinuousAffineMap.id ℝ E)⟩
  have hiu : (Homeomorph.refl u).f8 := ⟨id, hid hu, fun _ => rfl⟩
  have hiq : (Homeomorph.refl q).f8 := by
    refine ⟨id, ?_, fun _ => rfl⟩
    rw [← huv]
    exact bJZ (hid hu) (hid hv)
  have adq (x : u) : (x : E) ∈ w ↔ (x : E) ∈ W := by
    constructor
    · intro hx
      exact hW.1 (huw.subset ⟨x.property, hx⟩)
    · intro hx
      exact hw.1 (huW.subset ⟨x.property, hx⟩)
  obtain ⟨eb, heb, hebu, hebw⟩ := Homeomorph.a8h
    (Homeomorph.refl u) e hiu he adq
    (fun x hxu hxw => (hfix ⟨x, hxw⟩ (huw.subset ⟨hxu, hxw⟩)).symm)
  obtain ⟨ed, hed, qQo, _⟩ := hd.exists_extension hD eb heb
  have qQp : u ⊆ d := subset_union_left.trans hd.1
  have qQq : u ⊆ D := subset_union_left.trans hD.1
  have hwd : w ⊆ d := subset_union_right.trans hd.1
  have hWD : W ⊆ D := subset_union_right.trans hD.1
  have kdF (x : u) : ed ⟨x, qQp x.property⟩ = ⟨x, qQq x.property⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : D => (y : E)) (qQo ⟨x, Or.inl x.property⟩)).trans
      (hebu x)
  have kdG (x : w) : ed ⟨x, hwd x.property⟩ = ⟨e x, hWD (e x).property⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : D => (y : E)) (qQo ⟨x, Or.inr x.property⟩)).trans
      (hebw x)
  obtain ⟨H, hH, hHd, hHq, _, _⟩ := hs.kdH
    hs hd hds hD hDs hu huq hw hab kZ hu huq hW hab bwM ed hed
    (ed.aH0 (Homeomorph.refl u) qQp qQq kdF)
    (ed.aH0 e hwd hWD kdG)
    (Homeomorph.refl q) hiq
    (fun x => (congrArg (fun y : D => (y : E)) (kdF x)).symm)
  have aas (x : w) : H ⟨x, hds (hwd x.property)⟩ =
      ⟨e x, hDs (hWD (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : s => (y : E)) (hHd ⟨x, hwd x.property⟩)).trans
      (congrArg (fun y : D => (y : E)) (kdG x))
  refine ⟨H, hH, fun x _ => congrArg Subtype.val (aas x), ?_,
    H.aH0 e (hwd.trans hds) (hWD.trans hDs) aas⟩
  intro x hx
  exact hHq ⟨x, hx⟩
end Set
end
section
open Set Geometry aDv
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
theorem aayl
    (K G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (hdim : ∀ a ∈ G.faces, a.card ≤ 2)
    {v0 v1 v2 : E} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (hs : ({v0, v1, v2} : Finset E) ∈ K.faces)
    (hGT : G.space ⊆ convexHull ℝ ({v0, v1, v2} : Set E))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ
      (convexHull ℝ ({v0, v1, v2} : Set E))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ ({v0, v1, v2} : Set E)) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : E) ∉ intrinsicInterior ℝ (convexHull ℝ ({v0, v1, v2} : Set E)) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (aqe : ∃ C : G.lJ.pZ.ConnectedComponent,
      (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
        convexHull ℝ ({v0, v1} : Set E)) :
    let I := {C : G.lJ.pZ.ConnectedComponent //
      (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
        convexHull ℝ ({v0, v1} : Set E)}
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ))
      (n : I → ℕ) (e : ∀ i, Fin (n i + 2) ≃ i.val) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3)),
      let p : ∀ i, Fin (n i + 2) → ℝ × ℝ := fun i j => R ((e i j).val : E)
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (affineSpan ℝ ({v0, v1, v2} : Set E)) ∧
      F (0, 0) = v0 ∧ F (1, 0) = v1 ∧ F (0, 1) = v2 ∧
      F '' convexHull ℝ (range atV) = convexHull ℝ ({v0, v1, v2} : Set E) ∧
      F '' segment ℝ (0, 0) (1, 0) = convexHull ℝ ({v0, v1} : Set E) ∧
      (∀ i, Function.Injective (p i)) ∧
      (∀ i (r s : Fin (n i + 1)),
        segment ℝ ((p i) r.castSucc) ((p i) r.succ) ∩
            segment ℝ ((p i) s.castSucc) ((p i) s.succ) ⊆
          convexHull ℝ (({(p i) r.castSucc, (p i) r.succ} : Set (ℝ × ℝ)) ∩
            {(p i) s.castSucc, (p i) s.succ})) ∧
      (∀ i j, 0 ≤ (p i j).2) ∧
      (∀ i, Polygon.auJ (p i) ∩ {z : ℝ × ℝ | z.2 = 0} =
        {p i 0, p i (Fin.last (n i + 1))}) ∧
      Pairwise (fun i j => Disjoint (Polygon.auJ (p i)) (Polygon.auJ (p j))) ∧
      (∀ i, R '' i.val.toSimpleGraph.akK (fun v => (v.val : E)) =
        Polygon.auJ (p i)) ∧
      (∀ i, F '' Polygon.auJ (p i) =
        i.val.toSimpleGraph.akK (fun v => (v.val : E))) ∧
      (∀ i, c8 ℝ (i.val.toSimpleGraph.akK (fun v => (v.val : E)))
        {((e i 0).val : E), ((e i (Fin.last (n i + 1))).val : E)}) ∧
      (∀ i, Subtype.val '' {v : G.vertices | v ∈ i.val.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} =
        {((e i 0).val : E), ((e i (Fin.last (n i + 1))).val : E)}) ∧
      (∀ i, (P i).vH ∧ Function.Injective (P i)) ∧
      (∀ i j, 0 ≤ (P i j).2) ∧
      (∀ i, (P i).boundary ℝ = Polygon.auJ (p i) ∪
        segment ℝ (p i 0) (p i (Fin.last (n i + 1)))) ∧
      (∀ i, F '' (P i).boundary ℝ =
        i.val.toSimpleGraph.akK (fun v => (v.val : E)) ∪
          segment ℝ ((e i 0).val : E) ((e i (Fin.last (n i + 1))).val : E)) ∧
      (∀ i, closure (P i).inside ⊆ convexHull ℝ (range atV)) ∧
      ∃ i, c8 (ℝ × ℝ) (closure (P i).inside) ((P i).boundary ℝ) ∧
        closure (P i).inside ∩ {z : ℝ × ℝ | z.2 = 0} =
          segment ℝ (p i 0) (p i (Fin.last (n i + 1))) ∧
        closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
        Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  classical
  let I := {C : G.lJ.pZ.ConnectedComponent //
    (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
    Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
        (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
      convexHull ℝ ({v0, v1} : Set E)}
  change ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] E) (R : E →ᴬ[ℝ] (ℝ × ℝ))
    (n : I → ℕ) (e : ∀ i, Fin (n i + 2) ≃ i.val)
    (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3)), _
  let : Finite G.vertices := (G.asy hG).to_subtype
  let : Nonempty I := ⟨⟨aqe.choose, aqe.choose_spec⟩⟩
  have hdegree (v : G.vertices) :
      (G.lJ.pZ.neighborSet v).ncard ≤ 2 := by
    by_cases hv : (v : E) ∈ intrinsicInterior ℝ (convexHull ℝ ({v0, v1, v2} : Set E))
    · exact (hinterior v hv).le
    · rw [ayC v hv]
      norm_num
  obtain ⟨F, R, hRF, hFR, hF0, hF1, hF2, n8, u6, aae⟩ :=
    K.aaym G hG hdegree h01 h02 h12 hs hGT
  have fq (C : G.lJ.pZ.ConnectedComponent) :
      C.toSimpleGraph.akK (fun v => (v.val : E)) ∩
          intrinsicFrontier ℝ (convexHull ℝ ({v0, v1, v2} : Set E)) =
        Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      G.iNi hdim {v0, v1, v2}
        (by simp) (K.indep hs) (by simpa using hGT) (by simpa using hfinite)
        (by simpa using hinterior) (by simpa using ayC) C
  choose n e ae0 using fun i : I =>
    aae i.val i.property.1 (fq i.val) i.property.2
  let p : ∀ i, Fin (n i + 2) → ℝ × ℝ := fun i j => R ((e i j).val : E)
  have hp (i : I) : Function.Injective (p i) := (ae0 i).2.2.2.1
  have hinter (i : I) (r s : Fin (n i + 1)) :
      segment ℝ ((p i) r.castSucc) ((p i) r.succ) ∩
          segment ℝ ((p i) s.castSucc) ((p i) s.succ) ⊆
        convexHull ℝ (({(p i) r.castSucc, (p i) r.succ} : Set (ℝ × ℝ)) ∩
          {(p i) s.castSucc, (p i) s.succ}) := (ae0 i).2.2.2.2.1 r s
  have hup (i : I) (j : Fin (n i + 2)) : 0 ≤ (p i j).2 := (ae0 i).2.2.2.2.2.1 j
  have mJ (i : I) : Polygon.auJ (p i) ∩ {z : ℝ × ℝ | z.2 = 0} =
      {p i 0, p i (Fin.last (n i + 1))} := (ae0 i).2.2.2.2.2.2.1
  have mHm (i : I) : R '' i.val.toSimpleGraph.akK (fun v => (v.val : E)) =
      Polygon.auJ (p i) := (ae0 i).2.2.2.2.2.2.2.1
  have kdD (i : I) : F '' Polygon.auJ (p i) =
      i.val.toSimpleGraph.akK (fun v => (v.val : E)) := (ae0 i).2.2.2.2.2.2.2.2
  have hdis : Pairwise fun i j : I =>
      Disjoint (Polygon.auJ (p i)) (Polygon.auJ (p j)) := by
    intro i j hij
    have hcomp := G.lJ.pZ.e04
      ((↑) : G.vertices → E) Subtype.val_injective
      (fun {_ _ _ _} hvw hab => G.ftf hvw hab)
      (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
    apply disjoint_left.mpr
    intro x hxi hxj
    exact disjoint_left.mp hcomp
      ((kdD i).subset ⟨x, hxi, rfl⟩) ((kdD j).subset ⟨x, hxj, rfl⟩)
  obtain ⟨P, hP, hPu, hPb, hinner⟩ :=
    Polygon.aaxf n p hp hinter mJ hup hdis
  have hpoint (i : I) (j : Fin (n i + 2)) : F (p i j) = ((e i j).val : E) :=
    hFR (convexHull_subset_affineSpan _ (hGT (G.vertices_subset_space (e i j).val.property)))
  have hpT (i : I) (j : Fin (n i + 2)) :
      p i j ∈ convexHull ℝ (range atV) := by
    obtain ⟨x, hx, heq⟩ := n8.symm.subset (hGT (G.vertices_subset_space (e i j).val.property))
    have hpx : p i j = x := by
      change R ((e i j).val : E) = x
      rw [← heq, hRF x]
    exact hpx.symm ▸ hx
  have kdE (i : I) : Polygon.auJ (p i) ⊆ convexHull ℝ (range atV) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (convex_convexHull ℝ _).segment_subset (hpT i _) (hpT i _) hj
  refine ⟨F, R, n, e, P, hRF, hFR, hF0, hF1, hF2, n8, u6,
    hp, hinter, hup, mJ, hdis, mHm, kdD,
    (fun i => (ae0 i).2.1), (fun i => (ae0 i).2.2.1), hP, hPu, hPb, ?_, ?_, hinner⟩
  · intro i
    rw [hPb, image_union, kdD]
    congr 1
    exact (image_segment ℝ F.toAffineMap _ _).trans
      (congrArg₂ (segment ℝ) (hpoint i 0) (hpoint i (Fin.last (n i + 1))))
  · intro i
    apply (P i).c4B (hP i).1 (hP i).2 (convex_convexHull ℝ _)
    rintro x ⟨j, rfl⟩
    have hj := (hPb i).subset ((P i).aWK j)
    exact hj.elim (fun hx => kdE i hx)
      (fun hx => (convex_convexHull ℝ _).segment_subset (hpT i _) (hpT i _) hx)
end Geometry.SimplicialComplex
end
section
open Set Geometry
open scoped unitInterval
namespace Poincare.Topology
local notation "V3" => (Fin 3 → ℝ)
local notation "V4" => (Fin 4 → ℝ)
local notation "Sphere" => Geometry.aSp.sphere
local notation "Circle" => AddCircle (1 : ℝ)
variable {E Y ι : Type*} [Qd E] [Qd Y]
  [Nonempty Y] [Finite ι]
theorem qLp
    {P H : Set E} (hP : IsClosed P) (hH : IsClosed H) (hPc : IsPathConnected P)
    (C : (Y × unitInterval) ≃ₜ H)
    (aph : ∀ z : Y × unitInterval,
      (C z : E) ∈ P ↔ z.2 = 0 ∨ z.2 = 1)
    (D B : ι → Set V4) (hD : ∀ i, c8 V3 (D i) (B i))
    (hDS : ∀ i, D i ⊆ Sphere)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (hopen : ∀ i, IsOpen ((Subtype.val : Sphere → V4) ⁻¹' (D i \ B i))) :
    ¬ Nonempty ((P ∪ H : Set E) ≃ₜ (Sphere \ ⋃ i, D i \ B i : Set V4)) := by
  rintro ⟨e⟩
  obtain ⟨f, _, _, x, hx, gamma, p8, _⟩ :=
    qZE hP hH hPc C aph
  let eC : C((P ∪ H : Set E), (Sphere \ ⋃ i, D i \ B i : Set V4)) :=
    ⟨e, e.continuous⟩
  let f' : C((Sphere \ ⋃ i, D i \ B i : Set V4), Circle) :=
    f.comp ⟨e.symm, e.symm.continuous⟩
  have hcomp : f'.comp eC = f := by
    ext y
    exact congrArg f (e.symm_apply_apply y)
  have aag := Geometry.aSp.qN0
    D B hD hDS hdis hopen f' (e x) (gamma.map e.continuous)
  rw [Path.map_map] at aag
  change (gamma.map (f'.comp eC).continuous).Homotopic
    (Path.refl ((f'.comp eC) x)) at aag
  rw [hcomp] at aag
  have hcast := aag.pathCast hx.symm hx.symm
  have hrefl : (Path.refl (f x)).cast hx.symm hx.symm = Path.refl 0 := by
    ext t
    exact hx
  rw [hrefl] at hcast
  exact AddCircle.f55 1 (p8.symm.trans hcast)
end Poincare.Topology
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aayH
    {E X ι : Type*} [Qa E] [Qc ℝ E] [Qe E]
    [Qd X] {e : ι → Qb X (Fin 3 → ℝ)}
    (K : SimplicialComplex ℝ E) (g : E → X)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qb X (Fin 3 → ℝ),
      MapsTo g (K.jZ p).space B.source ∧
      (∀ i, (e i).symm.trans B ∈ jz (Fin 3 → ℝ)) ∧
      (K.jZ p).n9 (B ∘ g)) :
    ∃ (Q : K.acf 3 → Qb X (Fin 3 → ℝ))
      (A : K.acf 3 → E →ᴬ[ℝ] (Fin 3 → ℝ)),
      (∀ s i, (e i).symm.trans (Q s) ∈ jz (Fin 3 → ℝ)) ∧
      (∀ s, MapsTo g (convexHull ℝ (s.1 : Set E)) (Q s).source) ∧
      (∀ s, EqOn ((Q s) ∘ g) (A s) (convexHull ℝ (s.1 : Set E))) := by
  classical
  have hex (s : K.acf 3) :
      ∃ (Q : Qb X (Fin 3 → ℝ)) (A : E →ᴬ[ℝ] (Fin 3 → ℝ)),
        (∀ i, (e i).symm.trans Q ∈ jz (Fin 3 → ℝ)) ∧
        MapsTo g (convexHull ℝ (s.1 : Set E)) Q.source ∧
        EqOn (Q ∘ g) A (convexHull ℝ (s.1 : Set E)) := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < s.1.card by rw [s.2.2]; omega)
    obtain ⟨Q,hmap,hQ,q7⟩ := ac6 p (K.ala s.2.1 hp)
    have hs : s.1 ∈ (K.jZ p).faces :=
      ⟨s.2.1, by simpa only [Finset.insert_eq_of_mem hp] using s.2.1⟩
    obtain ⟨A,hA⟩ := q7 s.1 hs
    exact ⟨Q,A,hQ,hmap.mono_left ((K.jZ p).convexHull_subset_space hs),hA⟩
  choose Q A hQ hmap hA using hex
  exact ⟨Q,A,hQ,hmap,hA⟩
end PoincareMT.aY
end
section
open Set Geometry
open scoped BigOperators
namespace PoincareMT.aY
theorem aao9
    {E X : Type*} [Qa E] [Qc ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    (S : Set X) (hSV : Disjoint S (g '' K.vertices)) :
    Pairwise fun a b : K.acf 2 =>
      Disjoint ((g '' convexHull ℝ (a.1 : Set E)) ∩ S)
        ((g '' convexHull ℝ (b.1 : Set E)) ∩ S) := by
  classical
  intro a b hab
  apply disjoint_left.mpr
  rintro y ⟨⟨x, hx, rfl⟩, hxS⟩ ⟨⟨z, hz, hzx⟩, _⟩
  have bcz : z = x := hgi (K.convexHull_subset_space b.2.1 hz)
    (K.convexHull_subset_space a.2.1 hx) hzx
  have c9Z : x ∈ convexHull ℝ ((a.1 ∩ b.1 : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull a.2.1 b.2.1]
    exact ⟨hx, bcz ▸ hz⟩
  have hne : (a.1 ∩ b.1).Nonempty := by
    exact convexHull_nonempty_iff.mp ⟨x, c9Z⟩
  have hlt : (a.1 ∩ b.1).card < a.1.card := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left, ?_⟩
    intro heq
    have hsub : a.1 ⊆ b.1 := heq ▸ Finset.inter_subset_right
    exact hab (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [a.2.2, b.2.2])))
  have hc : (a.1 ∩ b.1).card = 1 := by
    have := hne.card_pos
    rw [a.2.2] at hlt
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
  have hxv : x = v := by
    simpa only [hv, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using c9Z
  have hva : v ∈ a.1 := Finset.mem_of_mem_inter_left
    (show v ∈ a.1 ∩ b.1 by rw [hv]; simp)
  exact disjoint_left.mp hSV hxS ⟨v, K.ala a.2.1 hva, congrArg g hxv.symm⟩
theorem qMP
    {E X : Type*} [Qa E] [Qc ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) [Fintype (K.acf 2)]
    (g : E → X) (hgi : InjOn g K.space)
    (S : Set X) (hSV : Disjoint S (g '' K.vertices))
    (hfinite : ∀ a : K.acf 2, ((g '' convexHull ℝ (a.1 : Set E)) ∩ S).Finite) :
    ((⋃ a : K.acf 2, g '' convexHull ℝ (a.1 : Set E)) ∩ S).ncard =
      ∑ a : K.acf 2, ((g '' convexHull ℝ (a.1 : Set E)) ∩ S).ncard := by
  rw [iUnion_inter]
  simpa only [finsum_eq_sum_of_fintype] using
    ncard_iUnion_of_finite hfinite (aao9 K g hgi S hSV)
theorem aapa
    {E X : Type*} [Qa E] [Qc ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (g : E → X) (hgi : InjOn g K.space)
    (S T : Set X) (hSV : Disjoint S (g '' K.vertices))
    (hTV : Disjoint T (g '' K.vertices))
    (hfinite : ∀ a : K.acf 2, ((g '' convexHull ℝ (a.1 : Set E)) ∩ S).Finite)
    (a : K.acf 2) {x y : X} (hxy : x ≠ y)
    (hx : x ∈ (g '' convexHull ℝ (a.1 : Set E)) ∩ S)
    (hy : y ∈ (g '' convexHull ℝ (a.1 : Set E)) ∩ S)
    (aeG : (g '' convexHull ℝ (a.1 : Set E)) ∩ T =
      ((g '' convexHull ℝ (a.1 : Set E)) ∩ S) \ {x, y})
    (abZ : ∀ b : K.acf 2, b ≠ a →
      (g '' convexHull ℝ (b.1 : Set E)) ∩ T =
        (g '' convexHull ℝ (b.1 : Set E)) ∩ S) :
    ((⋃ b : K.acf 2, g '' convexHull ℝ (b.1 : Set E)) ∩ T).ncard + 2 =
      ((⋃ b : K.acf 2, g '' convexHull ℝ (b.1 : Set E)) ∩ S).ncard := by
  classical
  let := K.bwK hK 2
  let := Fintype.ofFinite (K.acf 2)
  have aapb (b : K.acf 2) : ((g '' convexHull ℝ (b.1 : Set E)) ∩ T).Finite := by
    by_cases hba : b = a
    · subst b
      rw [aeG]
      exact (hfinite a).sdiff
    · rw [abZ b hba]
      exact hfinite b
  rw [qMP K g hgi T hTV aapb,
    qMP K g hgi S hSV hfinite]
  let f := fun b : K.acf 2 => ((g '' convexHull ℝ (b.1 : Set E)) ∩ S).ncard
  let f' := fun b : K.acf 2 => ((g '' convexHull ℝ (b.1 : Set E)) ∩ T).ncard
  have hp : ({x, y} : Set X) ⊆ (g '' convexHull ℝ (a.1 : Set E)) ∩ S :=
    pair_subset_iff.mpr ⟨hx, hy⟩
  have hcount : 2 ≤ f a := by
    have := ncard_le_ncard hp (hfinite a)
    simpa only [ncard_pair hxy] using this
  have bqZ : f' a = f a - 2 := by
    dsimp [f', f]
    rw [aeG, ncard_sdiff hp, ncard_pair hxy]
  have hrest : (∑ b ∈ Finset.univ.erase a, f' b) = ∑ b ∈ Finset.univ.erase a, f b := by
    apply Finset.sum_congr rfl
    intro b hb
    exact congrArg Set.ncard (abZ b (Finset.mem_erase.mp hb).1)
  change (∑ b, f' b) + 2 = ∑ b, f b
  rw [← Finset.sum_erase_add Finset.univ f' (Finset.mem_univ a),
    ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ a), hrest, bqZ]
  omega
end PoincareMT.aY
end
section
open Set Filter Geometry
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
theorem aaMh
    (K G : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hG : G.faces.Finite) (a1t : ∀ s ∈ G.faces, s.card ≤ 2)
    {p u v : E} (hp : p ∈ K.vertices) (hpG : p ∈ G.vertices)
    {d rim : Set E} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space))
    (A : E →ᵃ[ℝ] ℝ) (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ K.space ∩ {y | A y = 0} ↔ x ∈ segment ℝ p u ∪ segment ℝ p v)
    (hneg : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x}))
    {f : E → E} (hf : K.n9 f) (hfi : InjOn f K.space) (hfp : f p = p)
    (dUT : ∀ w ∈ K.vertices, 0 < A w → 0 < A (f w))
    (ft9 : ∀ w ∈ K.vertices, A w < 0 → A (f w) < 0)
    (clx : ∀ᶠ x in 𝓝 p,
      x ∈ G.space ↔ x ∈ f '' K.space ∩ {y | A y = 0}) :
    (G.lJ.pZ.neighborSet ⟨p, hpG⟩).ncard = 2 := by
  obtain ⟨n, Q, hQi, hQ, hQs, _, hn, hpos', hz, he, hnv, hpv⟩ :=
    K.qP7 hK hbound hp hd hdK hpd hopen
      A hu hv hinter hlocal hneg hpos
  let L := K.link p
  have hL : L.faces.Finite := bGT hK p
  have hLK : L.space ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact K.convexHull_subset_space hs.1 hxs
  have biT (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ 2 := by
    have h := hbound (insert p s) hs.2.2
    rw [Finset.card_insert_of_notMem hs.2.1] at h
    omega
  have hfL : L.n9 f := fun s hs => hf s hs.1
  have hcount := L.aaMr hL biT Q hQ hQi hQs A A
    hfL (hfi.mono hLK) hn.isPreconnected hpos'.isPreconnected
    (fun w hw => dUT w hw.1) (fun w hw => ft9 w hw.1)
    (fun w hw => hz w (L.vertices_subset_space hw)) he hnv hpv
  let M := hf.afc hfi
  have hM : M.faces.Finite := hf.apx hfi hK
  have hMs : M.space = f '' K.space := hf.akX hfi
  have hpM : p ∈ M.vertices := by
    rw [hf.aTS hfi]
    exact ⟨p, hp, hfp⟩
  have hMl : (M.link p).space = f '' L.space := by
    have h := hf.blI hfi hp
    change (M.link (f p)).space = f '' L.space at h
    simpa only [hfp] using h
  have iPo : ((M.link p).space ∩ {x | A x = 0}).ncard = 2 := by
    rw [hMl]
    exact hcount
  have hpA : A p = 0 :=
    ((mem_of_mem_nhds hlocal).mpr (Or.inl (left_mem_segment ℝ p u))).2
  apply M.aaMG G hM hG hpM hpG a1t A hpA iPo
  simpa only [hMs] using clx
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]
local notation "I" => Icc (0 : ℝ) 1
theorem cwo.ft4 (F : cwo K L)
    (hLK : L ≤ K) (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (rP : (L.aaQ s).vertices.ncard = 2)
    (hI : c8 ℝ (K.aaQ s).space (L.aaQ s).space) :
    ∃ g : E × ℝ → E,
      fF g ((L.m6 s).space ×ˢ I) ∧
      InjOn g ((L.m6 s).space ×ˢ I) ∧
      g '' ((L.m6 s).space ×ˢ I) = (K.m6 s).space ∧
      (∀ x ∈ (L.m6 s).space, g (x, 0) = x) ∧
      (∀ t ∈ L.faces, s ⊆ t → t.card = 3 → ∀ r ∈ I,
        g (t.centroid ℝ id, r) = F.map t r) ∧
      (∀ x ∈ (L.m6 s).space ×ˢ I, g x ∈ L.space ↔ x.2 = 0) ∧
      ∀ x ∈ (L.m6 s).space ×ˢ I,
        g x ∈ ((K.m6 s).link (s.centroid ℝ id)).space ↔
          x.1 ∈ (L.m6 s).space ∩
            ((K.m6 s).link (s.centroid ℝ id)).space ∨ x.2 = 1 := by
  classical
  obtain ⟨hN, kS, t, u, ht, hu, htc, huc, hst, hsu, htu, k9,
    hB, hW, _, hBW, htB, huB, _, _, hdis⟩ :=
    K.aaKz L hLK aIs kL hs hscard rP hI
  let W := (L.m6 s).space
  let N := (K.m6 s).space
  let B := ((K.m6 s).link (s.centroid ℝ id)).space
  let a : Bool → E := Bool.rec (t.centroid ℝ id) (u.centroid ℝ id)
  let f : Bool → ℝ → E := Bool.rec (F.map t) (F.map u)
  have ha : a false ≠ a true := by
    intro he
    have he' : (⟨t, ht⟩ : L.faces) = ⟨u, hu⟩ := L.aGt he
    exact htu (congrArg Subtype.val he')
  have hN' : c8 (ℝ × ℝ) N (W ∪ B) := by
    simpa only [union_comm] using hN
  have hWB : W ∩ B = {a false, a true} := by
    simpa only [inter_comm] using hBW
  have hf (i : Bool) : fF (f i) I := by
    cases i
    · exact F.afd t ht htc
    · exact F.afd u hu huc
  have hi (i : Bool) : InjOn (f i) I := by
    cases i
    · exact F.injective t ht htc
    · exact F.injective u hu huc
  have h0 (i : Bool) : f i 0 = a i := by
    cases i
    · exact F.central t ht htc
    · exact F.central u hu huc
  have hmaps (i : Bool) : f i '' I ⊆ B := by
    cases i
    · change F.map t '' I ⊆ B
      rw [F.image_eq t ht htc]
      exact htB
    · change F.map u '' I ⊆ B
      rw [F.image_eq u hu huc]
      exact huB
  have aKY : Disjoint (f false '' I) (f true '' I) := by
    change Disjoint (F.map t '' I) (F.map u '' I)
    rw [F.image_eq t ht htc, F.image_eq u hu huc]
    exact hdis
  obtain ⟨H, hH, hH0, hHf, hHB, hHW⟩ :=
    PoincareMT.aY.afP.mKT a hW ha hN' hB hWB
      zero_lt_one f hf hi h0 hmaps aKY
  obtain ⟨g, hg, hval⟩ := hH
  have hgi : InjOn g (W ×ˢ I) := by
    intro x hx y hy he
    have he' : H ⟨x, hx⟩ = H ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (H.injective he')
  have him : g '' (W ×ˢ I) = N := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval ⟨x, hx⟩) ▸ (H ⟨x, hx⟩).property
    · intro y hy
      let x := H.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      exact (hval x).symm.trans (congrArg Subtype.val (H.apply_symm_apply ⟨y, hy⟩))
  have haW (i : Bool) : a i ∈ W := by
    apply hW.1
    cases i <;> simp [a]
  have aas (i : Bool) (r : ℝ) (hr : r ∈ I) : g (a i, r) = f i r :=
    (hval ⟨(a i, r), haW i, hr⟩).symm.trans (hHf i ⟨r, hr⟩)
  have aar (y : E) (hy : y ∈ N) : y ∈ L.space ↔ y ∈ W :=
    ⟨fun h => kS.subset ⟨hy, h⟩, fun h => (kS.symm.subset h).2⟩
  refine ⟨g, hg, hgi, him, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hval ⟨(x, 0), hx, le_rfl, zero_le_one⟩).symm.trans (hH0 ⟨x, hx⟩)
  · intro v hv hsv hvc r hr
    rcases k9 v hv hsv hvc with rfl | rfl
    · exact aas false r hr
    · exact aas true r hr
  · intro x hx
    rw [← hval ⟨x, hx⟩]
    exact (aar _ (H ⟨x, hx⟩).property).trans (hHW ⟨x, hx⟩)
  · intro x hx
    change g x ∈ B ↔ x.1 ∈ W ∩ B ∨ x.2 = 1
    rw [← hval ⟨x, hx⟩, hWB]
    exact hHB ⟨x, hx⟩
end Geometry.SimplicialComplex
end
section
open Set Filter Geometry
open scoped Topology
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] [Qd X]
omit [FiniteDimensional ℝ E] in
theorem qV9
    (K B : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {S M : Set X} (H : K.space ≃ₜ S) (g : E → X)
    (hH : ∀ z : K.space, (H z : X) = g z)
    (hB : ∀ z ∈ K.space, g z ∈ M ↔ z ∈ B.space)
    (abp : ∀ p ∈ K.vertices, ∃ T : Qb X V3,
      MapsTo g (K.jZ p).space T.source ∧
      (K.jZ p).n9 (fun z => T (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ ell (T y) = 0 ∧ psi (T y) = 0)) :
    ∀ p ∈ K.vertices, ∃ (f : E → V2) (V : Set V2),
      (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
      IsOpen V ∧ f p ∈ V ∧
      ((V ⊆ f '' (K.jZ p).space ∧ Disjoint (K.jZ p).space B.space) ∨
        ∃ (ell : V2 →ᴬ[ℝ] ℝ) (v : V2), ell.contLinear v = 1 ∧
          V ∩ {z | 0 ≤ ell z} ⊆ f '' (K.jZ p).space ∧
          f '' (K.jZ p).space ⊆ {z | 0 ≤ ell z} ∧
          ∀ x ∈ (K.jZ p).space, x ∈ B.space ↔ ell (f x) = 0) := by
  intro p hp
  obtain ⟨T, hsource, n8, ayi⟩ := abp p hp
  have hsub : (K.jZ p).space ⊆ K.space :=
    SimplicialComplex.zV (fun _ hs => hs.1)
  have hgS (x : E) (hx : x ∈ K.space) : g x ∈ S := by
    rw [← hH ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  rcases ayi with ⟨ell, v, hv, hlocal, hdis⟩ |
    ⟨ell, psi, u, v, hu, hv, huv, hlocal, hmark⟩
  · have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h, LinearMap.zero_apply] at hval
      exact zero_ne_one hval
    obtain ⟨a, r, hra, har, haz⟩ :=
      ell.toAffineMap.ccX (F := V2) hell (by simp)
    obtain ⟨hf, hi, V, hV, hpV, amm, _⟩ :=
      gSS K hK H g hH hp T hsource n8 ell a r hra har haz
        univ (by intro y hy; simpa only [mem_univ, and_true] using hlocal y hy)
    refine ⟨fun z => r (T (g z)), V, hf, hi, hV, hpV, Or.inl ⟨?_, ?_⟩⟩
    · simpa only [inter_univ] using amm
    · apply disjoint_left.mpr
      intro x hx hxB
      exact disjoint_left.mp hdis (hsource hx) ((hB x (hsub hx)).mpr hxB)
  · have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h, LinearMap.zero_apply] at hval
      exact zero_ne_one hval
    obtain ⟨a, r, hra, har, haz⟩ :=
      ell.toAffineMap.ccX (F := V2) hell (by simp)
    obtain ⟨w, hw⟩ := mLK ell psi u v
      hu hv huv a r har haz
    have bbJ (y : X) (hy : y ∈ T.source) :
        y ∈ S ↔ ell (T y) = 0 ∧ r (T y) ∈ {z | 0 ≤ (psi.comp a) z} := by
      rw [hlocal y hy]
      constructor <;> intro h
      · exact ⟨h.1, by change 0 ≤ psi (a (r (T y))); rw [har h.1]; exact h.2⟩
      · refine ⟨h.1, ?_⟩
        have hh : 0 ≤ psi (a (r (T y))) := h.2
        simpa only [har h.1] using hh
    obtain ⟨hf, hi, V, hV, hpV, amm, kF⟩ :=
      gSS K hK H g hH hp T hsource n8 ell a r hra har haz
        {z | 0 ≤ (psi.comp a) z} bbJ
    refine ⟨fun z => r (T (g z)), V, hf, hi, hV, hpV,
      Or.inr ⟨psi.comp a, w, hw, amm, kF, ?_⟩⟩
    intro x hx
    have hz := ((hlocal (g x) (hsource hx)).mp (hgS x (hsub hx))).1
    change x ∈ B.space ↔ psi (a (r (T (g x)))) = 0
    have hm := hmark (g x) (hsource hx)
    simp only [hz, true_and] at hm
    rw [har hz, ← hm]
    exact (hB x (hsub hx)).symm
open Classical in
theorem qSI
    (e : ι → Qb X V3)
    (K0 B0 : SimplicialComplex ℝ E) (hK0 : K0.faces.Finite) (hB0 : B0.faces.Finite)
    (dty : B0.space ⊆ K0.space)
    {S M : Set X} (H0 : K0.space ≃ₜ S) (g : E → X)
    (hH0 : ∀ z : K0.space, (H0 z : X) = g z)
    (abw : e5 e g K0.space)
    (f7A : ∀ z ∈ K0.space, g z ∈ M ↔ z ∈ B0.space)
    (hlocal : ∀ x ∈ S, ∃ T : Qb X V3,
      x ∈ T.source ∧ (∀ i, (e i).symm.trans T ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0) ∧ Disjoint T.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ T.source, y ∈ S ↔ ell (T y) = 0 ∧ 0 ≤ psi (T y)) ∧
          ∀ y ∈ T.source, y ∈ M ↔ ell (T y) = 0 ∧ psi (T y) = 0)) :
    ∃ K B : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.aqi K0 ∧ B ≤ K ∧ B.space = B0.space ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ B.vertices) → t ∈ B.faces) ∧
      (∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {q : Finset E | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard =
          if t ∈ B.faces then 1 else 2) ∧
      (∀ v ∈ K.vertices, IsConnected (K.link v).space) ∧
      asa B.space := by
  classical
  have hgS (z : K0.space) : g z ∈ S := by
    rw [← hH0 z]
    exact (H0 z).property
  choose T hpoint lV ayi using fun z : K0.space => hlocal (g z) (hgS z)
  obtain ⟨K, marks, hK, asp, hmarks, ac6⟩ :=
    abw.egu K0 hK0 T lV hpoint
      (fun _ : Unit => B0) (fun _ => hB0) (fun _ => dty)
  let B := marks ()
  let H : K.space ≃ₜ S := (Homeomorph.setCongr asp.aaN).trans H0
  have hH (z : K.space) : (H z : X) = g z := hH0 ⟨z, asp.aaN ▸ z.property⟩
  have hBM (z : E) (hz : z ∈ K.space) : g z ∈ M ↔ z ∈ B.space := by
    rw [(hmarks ()).2.1]
    exact f7A z (asp.aaN ▸ hz)
  have abp : ∀ p ∈ K.vertices, ∃ C : Qb X V3,
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (fun z => C (g z)) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ C.source, y ∈ S ↔ ell (C y) = 0) ∧ Disjoint C.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ C.source, y ∈ S ↔ ell (C y) = 0 ∧ 0 ≤ psi (C y)) ∧
          ∀ y ∈ C.source, y ∈ M ↔ ell (C y) = 0 ∧ psi (C y) = 0) := by
    intro p hp
    obtain ⟨z, hsource, n8⟩ := ac6 p hp
    exact ⟨T z, hsource, n8, ayi z⟩
  obtain ⟨hpure, aKZ, abz⟩ :=
    K.kfL B hK (hmarks ()).1
      (hmarks ()).2.2 (qV9 K B hK H g hH hBM abp)
  refine ⟨K, B, hK, asp, (hmarks ()).1, (hmarks ()).2.1,
    (hmarks ()).2.2, hpure, ?_, ?_, ?_⟩
  · intro t ht htc
    have hc : (K.aaQ t).vertices.ncard =
        {q : Finset E | q ∈ K.faces ∧ q.card = 3 ∧ t ⊆ q}.ncard := by
      simpa only [htc] using K.a7d t
    exact hc.symm.trans (aKZ t ht htc)
  · intro v hv
    simpa only [K.aYo] using abz v hv
  · exact K.qWa B hK
      (hmarks ()).1 (hmarks ()).2.2
      (qV9 K B hK H g hH hBM abp)
end PoincareMT.aY
end
section
open Set Geometry
namespace ayp
theorem aaXn {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ H : shell 0 a ≃ₜ shell 0 c, H.f8 ∧
      ∀ x : shell 0 a, (H x : Ambient) = (c / a) • (x : Ambient) := by
  classical
  obtain ⟨K,hK,hKs⟩ := kgH 0 ha
  let L : Ambient →ᴬ[ℝ] Ambient := (c / a) • ContinuousAffineMap.id ℝ Ambient
  have hL : fF L (shell 0 a) :=
    ⟨K,hK,hKs,K.wY L⟩
  have hLi : InjOn L (shell 0 a) :=
    (smul_right_injective Ambient (div_pos hc ha).ne').injOn
  have hn (x : Ambient) : ‖L x‖ = c / a * ‖x‖ := by
    change ‖(c/a) • x‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hc ha)]
  have him : L '' shell 0 a = shell 0 c := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨norm_nonneg _,?_⟩
      rw [hn]
      calc
        c / a * ‖x‖ ≤ c / a * a := mul_le_mul_of_nonneg_left hx.2 (div_pos hc ha).le
        _ = c := div_mul_cancel₀ _ ha.ne'
    · intro hy
      refine ⟨(a/c) • y,⟨norm_nonneg _,?_⟩,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hc)]
        calc
          a / c * ‖y‖ ≤ a / c * c := mul_le_mul_of_nonneg_left hy.2 (div_pos ha hc).le
          _ = a := div_mul_cancel₀ _ hc.ne'
      · change (c/a) • ((a/c) • y) = y
        rw [smul_smul]
        have hr : c/a*(a/c) = 1 := by field_simp
        rw [hr,one_smul]
  obtain ⟨H,hH,anh⟩ := hL.akI hLi
  exact ⟨H.trans (Homeomorph.setCongr him),hH.setCongr rfl him, anh⟩
theorem aaW9 {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcb : c < b) :
    ∃ H : shell 0 b ≃ₜ shell 0 b, H.f8 ∧
      (∀ x : shell 0 b, ‖(x : Ambient)‖ ≤ a →
        (H x : Ambient) = (c/a) • (x : Ambient)) ∧
      (∀ x : shell 0 b, ‖(x : Ambient)‖ = b → H x = x) ∧
      ∀ x : shell 0 b, ‖(x : Ambient)‖ ≤ a ↔ ‖(H x : Ambient)‖ ≤ c := by
  classical
  obtain ⟨D,hD,bvi⟩ := aaXn ha hc
  obtain ⟨S,hS,dlQ⟩ := iQh ha hab hc hcb
  have hunion {r : ℝ} (hrb : r < b) : shell 0 r ∪ shell r b = shell 0 b := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1,hx.2.trans hrb.le⟩
      · exact ⟨norm_nonneg _,hx.2⟩
    · intro hx
      by_cases hxr : ‖x‖ ≤ r
      · exact Or.inl ⟨hx.1,hxr⟩
      · exact Or.inr ⟨(lt_of_not_ge hxr).le,hx.2⟩
  obtain ⟨K,hK,hKs⟩ := kgH 0 (ha.trans hab)
  have adq (x : shell 0 a) : (x : Ambient) ∈ shell a b ↔ (D x : Ambient) ∈ shell c b := by
    have hn : ‖(D x : Ambient)‖ = c/a*‖(x : Ambient)‖ := by
      rw [bvi,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hc ha)]
    constructor
    · intro hx
      have hxnorm : ‖(x : Ambient)‖ = a := le_antisymm x.property.2 hx.1
      have hn' : ‖(D x : Ambient)‖ = c := by rw [hn,hxnorm,div_mul_cancel₀ _ ha.ne']
      exact ⟨hn'.ge,hn'.le.trans hcb.le⟩
    · intro hx
      refine ⟨?_,x.property.2.trans hab.le⟩
      have hh : c/a*a ≤ c/a*‖(x : Ambient)‖ := by
        rw [div_mul_cancel₀ _ ha.ne',←hn]
        exact hx.1
      nlinarith [div_pos hc ha]
  have hagree (x : Ambient) (hx : x ∈ shell 0 a) (hs : x ∈ shell a b) :
      (D ⟨x,hx⟩ : Ambient) = S ⟨x,hs⟩ := by
    rw [bvi,(dlQ ⟨x,hs⟩).2.1 (le_antisymm hx.2 hs.1)]
  obtain ⟨G,hG,hGD,hGS⟩ := Homeomorph.kgI D S hD hS K hK
    (hKs.trans (hunion hab).symm) adq hagree
  let H := (Homeomorph.setCongr (hunion hab).symm).trans
    (G.trans (Homeomorph.setCongr (hunion hcb)))
  have hH : H.f8 := hG.setCongr (hunion hab) (hunion hcb)
  have cQ (x : shell 0 b) (hx : ‖(x : Ambient)‖ ≤ a) :
      (H x : Ambient) = (c/a) • (x : Ambient) :=
    (hGD ⟨x,⟨norm_nonneg _,hx⟩⟩).trans (bvi _)
  refine ⟨H,hH,cQ,?_,?_⟩
  · intro x hx
    apply Subtype.ext
    have hs : (x : Ambient) ∈ shell a b := ⟨by rw [hx]; exact hab.le,x.property.2⟩
    change (G ⟨x,_⟩ : Ambient) = x
    rw [hGS ⟨x,hs⟩,(dlQ ⟨x,hs⟩).2.2 hx,div_self (ha.trans hab).ne',one_smul]
  · intro x
    constructor
    · intro hx
      have hh := (D ⟨x,⟨norm_nonneg _,hx⟩⟩).property.2
      rwa [bvi,←cQ x hx] at hh
    · intro hx
      by_contra hxa
      have hs : (x : Ambient) ∈ shell a b := ⟨(lt_of_not_ge hxa).le,x.property.2⟩
      have heq : (H x : Ambient) = S ⟨x,hs⟩ := hGS ⟨x,hs⟩
      have hc' : c < ‖(H x : Ambient)‖ := by
        rw [heq,(dlQ ⟨x,hs⟩).1]
        have hm := aJT.f72 hab hcb (lt_of_not_ge hxa)
        rwa [(aJT.eg7 (c := c) (d := b) hab).1] at hm
      exact (not_lt_of_ge hx) hc'
end ayp
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] [Qd X]
omit [FiniteDimensional ℝ E] in
private theorem aaW3
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) :
    ∀ s ∈ (K.aaB.jZ p).faces,
      ∃ t ∈ (K.jZ p).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  intro s hs
  obtain ⟨a, ha, hchain, rfl, hpa⟩ :=
    (K.gRB hp s).mp hs
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  refine ⟨m.val, ⟨m.property, ?_⟩, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  · simpa only [Finset.insert_eq_of_mem (hpa m hm)] using m.property
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have him : i.val ⊆ m.val := by
      rcases hchain i hi m hm with h | h
      · exact h
      · exact hmax hi h
    exact convexHull_mono him
      (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))
theorem aaW4
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
    (hLK : L ≤ K) {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (HB : L.space ≃ₜ frontier R)
    (hHB : ∀ z : L.space, (HB z : X) = (g z : X))
    {p : E} (hp : p ∈ L.vertices)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (C : Set V3) (A : V3 →ₗ[ℝ] ℝ) (v : V3)
      (G : (K.m6 {p}).space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set V3)),
      A v = 1 ∧ Ql C ∧ Convex ℝ C ∧ (0 : V3) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ J.space = C) ∧
      c8 V3 (K.m6 {p}).space
        (((K.m6 {p}).link p).space ∪
          (L.m6 {p}).space) ∧
      G.f8 ∧
      (∀ x : (K.m6 {p}).space,
        (x : E) ∈ ((K.m6 {p}).link p).space ↔
          (G x : V3) ∈ frontier C) ∧
      ∀ x : (K.m6 {p}).space,
        A (G x : V3) = 0 ↔ (x : E) ∈ (L.m6 {p}).space := by
  classical
  have hpK : p ∈ K.vertices := hLK hp
  have aor := aaW3 K hpK
  have ab8 : (K.aaB.jZ p).space ⊆
      (K.jZ p).space := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := aor s hs
    exact (K.jZ p).convexHull_subset_space ht (hst hzs)
  have hbar := K.azA.aaN
  let aZz : R ≃ₜ K.aaB.space :=
    H.trans (Homeomorph.setCongr hbar.symm)
  have aaW5 (z : K.aaB.space) :
      (g z : X) = (aZz.symm z : X) :=
    hg ⟨z, hbar.subset z.property⟩
  have hpb : (g p : X) ∈ frontier R := by
    rw [← hHB ⟨p, L.vertices_subset_space hp⟩]
    exact (HB ⟨p, L.vertices_subset_space hp⟩).property
  have h := qZi K.aaB
    K.buk aZz g aaW5
    (K.gRC hpK) hpb B
    (fun z hz => hsource (ab8 hz)) (n8.cVI aor) wD
  rw [← K.bNp hpK] at h
  obtain ⟨C, A, v, G, hv, hC, hcv, hC0, am5, hpair, hG, hGb, hG0⟩ := h
  have hginj : InjOn (fun z => (g z : X)) K.space := by
    intro z hz w hw he
    apply congrArg Subtype.val (H.symm.injective (show
      H.symm (⟨z, hz⟩ : K.space) = H.symm ⟨w, hw⟩ from ?_))
    exact Subtype.ext ((hg ⟨z, hz⟩).symm.trans (he.trans (hg ⟨w, hw⟩)))
  have cW (z : E) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier R ↔ z ∈ L.space := by
    constructor
    · intro hzb
      obtain ⟨w, hw⟩ := HB.surjective ⟨g z, hzb⟩
      have hgw : (g w : X) = (g z : X) :=
        (hHB w).symm.trans (congrArg Subtype.val hw)
      have hwz := hginj (SimplicialComplex.zV hLK w.property) hz hgw
      exact hwz ▸ w.property
    · intro hzL
      rw [← hHB ⟨z, hzL⟩]
      exact (HB ⟨z, hzL⟩).property
  have hNK : (K.m6 {p}).space ⊆ K.space :=
    (SimplicialComplex.zV (K.bbp {p})).trans
      hbar.subset
  have hmarks : (K.m6 {p}).space ∩
      {z | (g z : X) ∈ frontier R} = (L.m6 {p}).space := by
    rw [← K.aQO L hLK {p}]
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      exact ⟨hz, (cW z (hNK hz)).mp hzb⟩
    · rintro ⟨hz, hzL⟩
      exact ⟨hz, (cW z (hNK hz)).mpr hzL⟩
  rw [hmarks] at hpair
  refine ⟨C, A, v, G, hv, hC, hcv, hC0, am5, hpair, hG, hGb, ?_⟩
  intro x
  rw [hG0 x, ← hmarks]
  exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaxe
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {R D : Set X}
    (hR : Ql R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R),
      Qj F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : Qb X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).aaQ t).vertices.ncard = 2) ∧
      ∀ p ∈ (A 0).vertices, IsConnected ((A 0).aaQ {p}).space := by
  classical
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX⟩ :=
    aaxk hR he hDR b
  have fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ (A 0).space := by
    intro z hz
    rw [hBs]
    exact bUK H F g hHF hg he.closed.frontier_subset ⟨z, hz⟩
  obtain ⟨HB, hHB, _⟩ := mNs
    (SimplicialComplex.zV (hA 0).1)
    he.closed.frontier_subset H g hg fq
  have awY := dtL K (A 0) hK (hA 0).1
    he.closed.frontier_subset H g hg fq (by
      intro p hp
      obtain ⟨B, hsource, _, n8, wD⟩ := ac6 p hp
      exact ⟨B, hsource, n8, wD⟩)
  exact ⟨s, F, K, A, H, g, HB, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, awY⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
theorem qOc
    (K T P N : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hTK : T ≤ K) (hPT : P ≤ T) (hNP : N ≤ P)
    (kL : ∀ a ∈ T.faces, (∀ v ∈ a, v ∈ P.vertices) → a ∈ P.faces)
    (hcover : T.faces = ⋃ p : N.vertices, (K.jZ p).faces)
    (abp : ∀ p : N.vertices, ∃ f : E → (Fin 3 → ℝ),
      (K.jZ p).n9 f ∧ InjOn f (K.jZ p).space ∧
      f p 0 = 0 ∧ f p ∈ interior (f '' (K.jZ p).space) ∧
      (P.jZ p).space = (K.jZ p).space ∩ {x | 0 ≤ f x 0}) :
    ∀ a ∈ P.faces, ∃ b ∈ P.faces, a ⊆ b ∧ b.card = 4 := by
  intro a ha
  obtain ⟨p, hpa⟩ := mem_iUnion.mp (hcover.subset (hPT ha))
  have hPK : P ≤ K := fun _ hs => hTK (hPT hs)
  have hpP : (p : E) ∈ P.vertices := hNP p.property
  have hpK : (p : E) ∈ K.vertices := hPK hpP
  have kcL : K.jZ (p : E) ≤ T := by
    intro b hb
    exact hcover.symm.subset (mem_iUnion.mpr ⟨p, hb⟩)
  have aaxx : insert (p : E) a ∈ T.faces := kcL
    ⟨hpa.2, by simpa only [Finset.insert_idem] using hpa.2⟩
  have aaxy : insert (p : E) a ∈ P.faces := kL _ aaxx (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hpP
    · exact P.ala ha hv)
  have aaxz : a ∈ (P.jZ p).faces := ⟨ha, aaxy⟩
  obtain ⟨f, hf, hfi, hzero, hint, kH⟩ := abp p
  obtain ⟨_, _, _, _, _, _, _, _, hball, _, _, _⟩ :=
    K.qPU P hK hPK hpK hf hfi hzero hint kH
  have cB1 : P.jZ (p : E) ≤ K.jZ p :=
    fun _ hs => ⟨hPK hs.1, hPK hs.2⟩
  have hfP : (P.jZ p).n9 f := fun b hb => hf b (cB1 hb)
  obtain ⟨b, hb, hab, hbc⟩ := (P.jZ p).aaxA
    (bnr (hK.subset hPK) p) hball hfP
    (hfi.mono (zV cB1)) aaxz
  exact ⟨b, hb.1, hab, by simpa using hbc⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem oG.f56
    {X ι : Type*} [Qd X] [T2Space X]
    {e : ι → Qb X V3} {S : Set X}
    (s : oG e S) (Q : Qb X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    {w : V3} (hw : w ∈ P.space) (hwJ : w ∈ interior J.space) :
    ∃ d q : Set V3, c8 V2 d q ∧ d ⊆ P.space ∧
      w ∈ d \ q ∧ IsOpen ((Subtype.val : P.space → V3) ⁻¹' (d \ q)) := by
  obtain ⟨g, hg, hgS, hgi, hright, hleft, himage⟩ :=
    s.kcy Q hQ J P hJ hJQ hP hPs
  obtain ⟨H, hH, anh⟩ := hg.akI hgi
  let O : Set (sphere (0 : V3) 1) :=
    (fun x => s.map x) ⁻¹' (Q.source ∩ Q ⁻¹' interior J.space)
  have hO : IsOpen O := (Q.isOpen_inter_preimage isOpen_interior).preimage
    s.afd.continuousOn.domRestrict
  have iMV : (⟨g w, hgS hw⟩ : sphere (0 : V3) 1) ∈ O := by
    change s.map (g w) ∈ Q.source ∧ Q (s.map (g w)) ∈ interior J.space
    rw [hright w hw]
    exact ⟨Q.map_target (hJQ (interior_subset hwJ)),
      (Q.right_inv (hJQ (interior_subset hwJ))).symm ▸ hwJ⟩
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hO
  have mEx : g w ∈ U := (Set.ext_iff.mp hUeq ⟨g w, hgS hw⟩).mpr iMV
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨B, hB, hBs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let K := B.aVZ (closedBall (0 : V3) 1)
  have hK : K.faces.Finite := B.a8i _ hB
  have hKs : K.space = sphere (0 : V3) 1 := by
    rw [B.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hBs,
      frontier_closedBall _ one_ne_zero]
  let C := closedBall (0 : V3) 1
  let F : sphere (0 : V3) 1 ≃ₜ frontier C :=
    Homeomorph.setCongr (frontier_closedBall (0 : V3) one_ne_zero).symm
  have hF : F.f8 :=
    ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ V3)⟩,
      fun _ => rfl⟩
  obtain ⟨D, R, hD, hDU, qN2, hopen⟩ :=
    hF.aarr (isCompact_closedBall _ _)
      (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall
        (mem_ball_self zero_lt_one)⟩ (V := V2) (by simp)
      ⟨g w, hgS hw⟩ hU mEx
  have egc : D ⊆ g '' P.space := by
    intro x hx
    obtain ⟨hxS, hxU⟩ := hDU hx
    have xQ : (⟨x, hxS⟩ : sphere (0 : V3) 1) ∈ O :=
      (Set.ext_iff.mp hUeq ⟨x, hxS⟩).mp hxU
    exact himage.symm.subset ⟨hxS, xQ.1, interior_subset xQ.2⟩
  let d := P.space ∩ g ⁻¹' D
  let q := P.space ∩ g ⁻¹' R
  have hball : c8 V2 d q := hH.dHT hD egc anh
  refine ⟨d, q, hball, inter_subset_left, ⟨⟨hw, qN2.1⟩, fun h => qN2.2 h.2⟩, ?_⟩
  let gS : P.space → sphere (0 : V3) 1 := fun x => ⟨g x, hgS x.property⟩
  have aars : Qj gS := hg.continuousOn.domRestrict.subtype_mk _
  have heq : (Subtype.val : P.space → V3) ⁻¹' (d \ q) =
      gS ⁻¹' ((Subtype.val : sphere (0 : V3) 1 → V3) ⁻¹' (D \ R)) := by
    ext x
    simp only [d, q, gS, mem_preimage, mem_sdiff, mem_inter_iff, x.property, true_and]
  rw [heq]
  exact hopen.preimage aars
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-(1 / 4 : ℝ)) (1 / 4)
local notation "Io" => Ioo (-(1 / 4 : ℝ)) (1 / 4)
noncomputable def e4W (a : ℝ) : E →ᴬ[ℝ] E :=
  (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
    ((4 * a) • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
theorem ab02 {a : ℝ} (ha : 0 < a) :
    MapsTo (e4W a) (Q ×ˢ I) (Q ×ˢ Icc (-a) a) := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  change -a ≤ 4 * a * z.2 ∧ 4 * a * z.2 ≤ a
  constructor <;> nlinarith [hz.2.1, hz.2.2]
theorem ab03 {a : ℝ} (ha : 0 < a) :
    e4W a '' (Q ×ˢ Io) = Q ×ˢ Ioo (-a) a := by
  have jg : 0 < 4 * a := by positivity
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hz.1, ?_⟩
    change -a < 4 * a * z.2 ∧ 4 * a * z.2 < a
    constructor <;> nlinarith [hz.2.1, hz.2.2]
  · intro z hz
    refine ⟨(z.1, z.2 / (4 * a)), ⟨hz.1, ?_⟩, ?_⟩
    · constructor
      · apply (lt_div_iff₀ jg).mpr
        linarith [hz.2.1]
      · apply (div_lt_iff₀ jg).mpr
        linarith [hz.2.2]
    · change (z.1, 4 * a * (z.2 / (4 * a))) = z
      exact Prod.ext rfl (mul_div_cancel₀ z.2 jg.ne')
theorem ab04 {a : ℝ} (ha : 0 < a) (q : E → E)
    (hq : fF q (Q ×ˢ Icc (-a) a))
    (hqi : InjOn q (Q ×ˢ Icc (-a) a))
    (hqm : MapsTo q (Q ×ˢ Icc (-a) a)
      (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))
    (hqc : ∀ z ∈ Q, q (z, 0) = (z, 0))
    (hopen : IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
      (q '' (Q ×ˢ Ioo (-a) a)))) :
    fF (q ∘ e4W a) (Q ×ˢ I) ∧
      InjOn (q ∘ e4W a) (Q ×ˢ I) ∧
      MapsTo (q ∘ e4W a) (Q ×ˢ I)
        (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ z ∈ Q, (q ∘ e4W a) (z, 0) = (z, 0)) ∧
      IsOpen ((fun z : Q × ℝ => ((z.1 : V2), z.2)) ⁻¹'
        ((q ∘ e4W a) '' (Q ×ˢ Io))) := by
  let r := e4W a
  have aLk := ab02 ha
  have hri : Function.Injective r := by
    intro x y hxy
    have fO := congrArg (fun z : E => z.1) hxy
    change x.1 = y.1 at fO
    have kJ : 4 * a * x.2 = 4 * a * y.2 :=
      congrArg (fun z : E => z.2) hxy
    exact Prod.ext fO (mul_left_cancel₀ (by positivity : 4 * a ≠ 0) kJ)
  obtain ⟨K, hK, hKS⟩ := dvh
    (show -(1 / 4 : ℝ) < 1 / 4 by norm_num)
  have hr : fF r (Q ×ˢ I) :=
    ⟨K, hK, hKS, K.wY r⟩
  refine ⟨hq.comp hr aLk, fun x hx y hy hxy =>
    hri (hqi (aLk hx) (aLk hy) hxy), hqm.comp aLk, ?_, ?_⟩
  · intro z hz
    change q (z, 4 * a * 0) = (z, 0)
    rw [mul_zero]
    exact hqc z hz
  · rw [Set.image_comp, ab03 ha]
    exact hopen
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem rrz
    {X ι : Type*} [Qd X]
    (e : ι → Qb X V3) {S T M U : Set X}
    (hU : IsOpen U) (hT : T = S ∩ U)
    (hlocal : ∀ x ∈ S, ∃ D : Qb X V3,
      x ∈ D.source ∧ (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ D.source, y ∈ S ↔ ell (D y) = 0) ∧ Disjoint D.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ D.source, y ∈ S ↔ ell (D y) = 0 ∧ 0 ≤ psi (D y)) ∧
          ∀ y ∈ D.source, y ∈ M ↔ psi (D y) = 0)) :
    ∀ x ∈ T, ∃ D : Qb X V3,
      x ∈ D.source ∧ (∀ i, (e i).symm.trans D ∈ jz V3) ∧
      ((∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          (∀ y ∈ D.source, y ∈ T ↔ ell (D y) = 0) ∧ Disjoint D.source M) ∨
        ∃ (ell psi : V3 →ᴬ[ℝ] ℝ) (u v : V3),
          psi.contLinear u = 1 ∧ ell.contLinear v = 1 ∧ psi.contLinear v = 0 ∧
          (∀ y ∈ D.source, y ∈ T ↔ ell (D y) = 0 ∧ 0 ≤ psi (D y)) ∧
          ∀ y ∈ D.source, y ∈ M ↔ psi (D y) = 0) := by
  intro x hx
  have rtf := hT.subset hx
  obtain ⟨D, hxD, hc, hk⟩ := hlocal x rtf.1
  refine ⟨D.restrOpen U hU, ⟨hxD, rtf.2⟩, ?_, ?_⟩
  · intro i
    apply (amL _).mpr
    exact ((amL _).mp (hc i)).mono
      ((e i).symm.trans (D.restrOpen U hU)).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
  · rcases hk with ⟨ell, v, hv, hs, hd⟩ | ⟨ell, psi, u, v, hu, hv, huv, hs, hm⟩
    · left
      refine ⟨ell, v, hv, ?_, hd.mono_left inter_subset_left⟩
      intro y hy
      change y ∈ T ↔ ell (D y) = 0
      rw [hT, mem_inter_iff, and_iff_left hy.2]
      exact hs y hy.1
    · right
      refine ⟨ell, psi, u, v, hu, hv, huv, ?_, fun y hy => hm y hy.1⟩
      intro y hy
      change y ∈ T ↔ ell (D y) = 0 ∧ 0 ≤ psi (D y)
      rw [hT, mem_inter_iff, and_iff_left hy.2]
      exact hs y hy.1
open Classical in
theorem rrm
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qe E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (D : K.lJ.pZ.ConnectedComponent) :
    ∃ U : Set E, IsOpen U ∧ K.space ∩ U = (K.abX D).space := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let V (i : K.lJ.pZ.ConnectedComponent) : Set K.space :=
    Subtype.val ⁻¹' (K.abX i).space
  have iUt : (⋃ i, V i) = univ := by
    ext z
    simp only [V, mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (K.eCq.symm.subset z.property)
  have ho := (dO.q71 V
    (fun i => ((K.abX i).adC
      (hK.subset (K.aqj i))).isClosed.preimage continuous_subtype_val)
    (fun i j hij => (K.c4W hij).preimage _)
    iUt D).2
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp ho
  refine ⟨U, hU, ?_⟩
  ext z
  constructor
  · rintro ⟨hzK, hzU⟩
    exact (congrArg (fun W : Set K.space => (⟨z, hzK⟩ : K.space) ∈ W) heq).mp hzU
  · intro hzD
    have hzK := SimplicialComplex.zV (K.aqj D) hzD
    exact ⟨hzK, (congrArg (fun W : Set K.space => (⟨z, hzK⟩ : K.space) ∈ W) heq).mpr hzD⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem rBU
    {S sq A U W L R : Set P2} {a b : P2}
    (hS : c8 P2 S sq)
    (hA : c8 P2 A (U ∪ ((L ∪ W) ∪ R)))
    (hD : c8 P2 (S ∩ A) (W ∪ (sq ∩ A)))
    (hW : c8 ℝ W {a, b})
    (hu : c8 ℝ (sq ∩ A) {a, b}) (hab : a ≠ b)
    (kZ : (sq ∩ A) \ {a, b} ⊆ A \ (U ∪ ((L ∪ W) ∪ R)))
    (hUS : Disjoint U S) (hLS : L ∩ S = {a}) (hRS : R ∩ S = {b})
    (hWS : W ⊆ S) (hLa : a ∈ L) (hRb : b ∈ R) :
    c8 P2 (A \ interior S) ((U ∪ (sq ∩ A)) ∪ (L ∪ R)) := by
  obtain ⟨V, _, hcover, hinter, hball, _⟩ :=
    hA.dua hD inter_subset_right hW
      (fun z hz ↦ Or.inr (Or.inl (Or.inr hz))) hu hab kZ
  have hVL : V = (U ∪ L) ∪ R := by
    ext z
    constructor
    · intro hz
      rcases hcover.subset (Or.inr hz) with hzU | (hzL | hzW) | hzR
      · exact Or.inl (Or.inl hzU)
      · exact Or.inl (Or.inr hzL)
      · rcases hinter.subset ⟨hzW, hz⟩ with rfl | rfl
        · exact Or.inl (Or.inr hLa)
        · exact Or.inr hRb
      · exact Or.inr hzR
    · intro hz
      have brL : z ∈ U ∪ ((L ∪ W) ∪ R) := by
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr h)
      rcases hcover.symm.subset brL with hzW | hzV
      · have rP : z ∈ ({a, b} : Set P2) := by
          rcases hz with (h | h) | h
          · exact (disjoint_left.mp hUS h (hWS hzW)).elim
          · exact Or.inl (hLS.subset ⟨h, hWS hzW⟩)
          · exact Or.inr (hRS.subset ⟨h, hWS hzW⟩)
        exact (hinter.symm.subset rP).2
      · exact hzV
  have hset : A \ ((S ∩ A) \ (sq ∩ A)) = A \ interior S := by
    rw [hS.aYn rfl]
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hset, hVL] at hball
  convert hball using 1
  ext z
  simp only [mem_union, mem_inter_iff]
  tauto
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem acBe
    {E Q₀ Q₁ W₀ W₁ : Set P2} {a₀ b₀ a₁ b₁ : P2}
    (hE : c8 P2 E (((E ∩ (Q₀ ∪ Q₁)) ∪ W₀) ∪ W₁))
    (hW₀ : c8 ℝ W₀ {a₀, b₀})
    (hW₁ : c8 ℝ W₁ {a₁, b₁})
    (geC : Disjoint W₀ W₁) (hQ₀ : IsClosed Q₀) (hQ₁ : IsClosed Q₁)
    (bYP : Disjoint Q₀ Q₁)
    (i2Y : W₀ ∩ Q₀ = {a₀}) (i2Z : W₀ ∩ Q₁ = {b₀})
    (i20 : W₁ ∩ Q₀ = {a₁}) (i21 : W₁ ∩ Q₁ = {b₁})
    (l : I ≃ₜ W₀) (r : I ≃ₜ W₁) (hl : l.f8) (hr : r.f8)
    (hl0 : (l ⟨0, by norm_num⟩ : P2) = a₀)
    (hl1 : (l ⟨1, by norm_num⟩ : P2) = b₀)
    (hr0 : (r ⟨0, by norm_num⟩ : P2) = a₁)
    (hr1 : (r ⟨1, by norm_num⟩ : P2) = b₁) :
    ∃ H : Sq ≃ₜ E, H.f8 ∧
      (∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) = l t) ∧
      (∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) = r t) ∧
      (∀ z : Sq, (H z : P2) ∈ Q₀ ↔ (z : P2).2 = 0) ∧
      (∀ z : Sq, (H z : P2) ∈ Q₁ ↔ (z : P2).2 = 1) := by
  obtain ⟨h₀, h₁⟩ := acA7 hE hW₀ hW₁ geC
    hQ₀ hQ₁ bYP i2Y i2Z i20 i21
  have haa : a₀ ≠ a₁ := fun h ↦ disjoint_left.mp geC
    (hW₀.1 (Or.inl rfl)) (h ▸ hW₁.1 (Or.inl rfl))
  have hbb : b₀ ≠ b₁ := fun h ↦ disjoint_left.mp geC
    (hW₀.1 (Or.inr rfl)) (h ▸ hW₁.1 (Or.inr rfl))
  obtain ⟨p, hp, hp0, hp1⟩ := h₀.aDH haa
  obtain ⟨q, hq, hq0, hq1⟩ := h₁.aDH hbb
  have rCK : W₀ ⊆ E := fun _ h ↦ hE.1 (Or.inl (Or.inr h))
  have rCL : W₁ ⊆ E := fun _ h ↦ hE.1 (Or.inr h)
  have kS {W Q : Set P2} {a : P2} (hWE : W ⊆ E) (hWQ : W ∩ Q = {a}) :
      (E ∩ Q) ∩ W = {a} := by
    rw [← hWQ]
    ext x
    constructor
    · rintro ⟨⟨_, hQ⟩, hW⟩
      exact ⟨hW, hQ⟩
    · rintro ⟨hW, hQ⟩
      exact ⟨⟨hWE hW, hQ⟩, hW⟩
  have hball : c8 P2 E (((E ∩ Q₀) ∪ (E ∩ Q₁)) ∪ (W₀ ∪ W₁)) := by
    convert hE using 1
    ext x
    simp only [mem_union, mem_inter_iff]
    tauto
  obtain ⟨H, hH, hHp, hHq, hHl, hHr⟩ := mSE hball
    p q l r hp hq hl hr hp0 hp1 hq0 hq1 hl0 hl1 hr0 hr1
    (bYP.mono inter_subset_right inter_subset_right) geC
    (kS rCK i2Y) (kS rCL i20)
    (kS rCK i2Z) (kS rCL i21)
  refine ⟨H, hH, hHl, hHr, ?_, ?_⟩
  · intro z
    simpa only [mem_inter_iff, (H z).property, true_and] using
      kiB H p (by norm_num) hHp z
  · intro z
    simpa only [mem_inter_iff, (H z).property, true_and] using
      kiB H q (by norm_num) hHq z
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Step.acxb
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ : SimplicialComplex ℝ V) {σ : Finset V} (hσ : σ ∈ K.faces)
    {boundary : Set V} (lW : boundary ⊆ K₀.space)
    {R : Set M} {j : V → t.Carrier}
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary)
    (Q : Qb t.Carrier E)
    (B : Qb s.Carrier E)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (n8 : ∀ x ∈ convexHull ℝ (σ : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (oq : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) :
    ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧ Convex ℝ L.space ∧ L.space ⊆ J.space ∧
      (∀ x ∈ convexHull ℝ (σ : Set V),
        x ∉ K₀.space → Q (j x) ∈ interior L.space) ∧
      ((L.space = J.space ∧ Q.source ⊆ interior (t.projection ⁻¹' R)) ∨
        ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
          L.space = J.space ∩ {z | 0 ≤ ell z} ∧
          (∀ y ∈ Q.source, y ∈ t.projection ⁻¹' R ↔ 0 ≤ ell (Q y)) ∧
          ∀ y ∈ Q.source,
            y ∈ frontier (t.projection ⁻¹' R) ↔ ell (Q y) = 0) := by
  rcases oq with lU | ⟨ell, hell, kF, cW⟩
  · refine ⟨J, hJ, hcv, Subset.rfl, fun x hx _ => (n8 x hx).2,
      Or.inl ⟨rfl, ?_⟩⟩
    intro y hy
    have hp : y ∈ interior
        ((step.projection ∘ step.inclusion) ⁻¹' (s.projection ⁻¹' R)) :=
      preimage_interior_subset_interior_preimage
        (step.projection.continuous.comp step.inclusion.continuous) (lU (hmaps hy))
    rw [← step.c5z R] at hp
    exact hp
  · obtain ⟨L, _, hL, _, hLs, _⟩ :=
      J.q07 hJ ell.toAffineMap
    have j4 : ∀ y ∈ Q.source,
        y ∈ t.projection ⁻¹' R ↔ 0 ≤ ell (Q y) := by
      intro y hy
      rw [step.c5z R]
      change step.projection (step.inclusion y) ∈ s.projection ⁻¹' R ↔ _
      rw [hval y]
      exact kF _ (hmaps hy)
    have rBv : ∀ y ∈ Q.source,
        y ∈ frontier (t.projection ⁻¹' R) ↔ ell (Q y) = 0 := by
      intro y hy
      rw [step.frontier_preimage R]
      change step.projection (step.inclusion y) ∈ frontier (s.projection ⁻¹' R) ↔ _
      rw [hval y]
      exact cW _ (hmaps hy)
    have iYt : Convex ℝ L.space := by
      rw [hLs]
      exact hcv.inter ((convex_Ici (0 : ℝ)).affine_preimage ell.toAffineMap)
    refine ⟨L, hL, iYt, hLs.subset.trans inter_subset_left, ?_,
      Or.inr ⟨ell, hell, hLs, j4, rBv⟩⟩
    exact Q.abg4 ell hLs (K.convexHull_subset_space hσ)
      lW hjR kZ (fun x hx => (n8 x hx).1) j4 rBv
      (fun x hx => (n8 x hx).2)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
  {Q : Qb t.Carrier E}
  {B : Qb s.Carrier E} {J : SimplicialComplex ℝ E}
  {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
theorem bjO.dII
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    {ajg : V → t.Carrier} (heq : EqOn ajg j K₀.space)
    (a : K₀.faces) :
    (motion.targets a).space = B ''
      (((step.projection ∘ step.inclusion) ∘ ajg) ''
        convexHull ℝ (a.val : Set V) ∩ B.source) ∩ motion.support.space := by
  have himage : ((step.projection ∘ step.inclusion) ∘ ajg) ''
      convexHull ℝ (a.val : Set V) =
      ((step.projection ∘ step.inclusion) ∘ j) '' convexHull ℝ (a.val : Set V) :=
    image_congr (fun x hx => congrArg (step.projection ∘ step.inclusion)
      (heq (K₀.convexHull_subset_space a.property hx)))
  rw [himage]
  exact motion.e3b a
theorem bjO.c48
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    {ajg : V → t.Carrier}
    (heq : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    {x : V} (hx : x ∈ K₁.space) (hxQ : j x ∈ Q.source)
    (hxC : Q (j x) ∈ motion.support.space) :
    Q (ajg x) = motion.coordinates.map 1 (Q (j x)) := by
  have lU : motion.coordinates.map 1 (Q (j x)) ∈ motion.support.space :=
    (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  rw [heq hx]
  change Q (motion.ambient 1 (j x)) = motion.coordinates.map 1 (Q (j x))
  rw [motion.dgU 1 hxQ]
  exact Q.right_inv (motion.cVO lU)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.f9L
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    {Q : Qb t.Carrier E}
    {B : Qb s.Carrier E} {J : SimplicialComplex ℝ E}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (old : K₀.faces) {w : E}
    (hsource : w ∈ motion.coordinates.map 1 '' motion.source.space)
    (hfree : w ∉ motion.bQZ.space)
    (htarget : w ∈ (motion.targets old).space) :
    ∃ a b : Finset E,
      a ∈ motion.aJV.faces ∧ a ∉ motion.aH3.faces ∧
      b ∈ (motion.targets old).faces ∧
      w ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set E))) ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set E)) ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) =
        motion.plane ∧
      b.card ≤ old.val.card ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)) ⊓
        affineSpan ℝ (b : Set E)).direction) + Module.finrank ℝ motion.plane.direction =
        (a.card - 1) + (b.card - 1) := by
  have hfinite : motion.aJV.faces.Finite :=
    motion.duy.subset motion.cw6
  have aWW : motion.aJV.n9 (motion.coordinates.map 1) :=
    fun a ha => motion.bQ6 a (motion.cw6 ha)
  have hfix : EqOn (motion.coordinates.map 1) id motion.aH3.space :=
    fun z hz => motion.coordinates.a4Q 1 z (motion.bU8.subset hz)
  have exx : w ∈ motion.coordinates.map 1 '' motion.aJV.space := by
    rw [motion.dux]
    exact hsource
  have fYm : w ∉ motion.aH3.space :=
    fun hw => hfree (motion.bU8.subset hw)
  obtain ⟨a, ha, ha0, hwa, fvS, aM5, hcard, hind⟩ :=
    SimplicialComplex.n9.mWa hfinite aWW
      (motion.coordinates.map 1).injective.injOn motion.aH3 hfix exx fYm
  obtain ⟨b, hb, hwb⟩ := (motion.targets old).aYl
    (motion.cMA old) htarget
  have hspan : affineSpan ℝ
      (motion.coordinates.map 1 '' (a : Set E) ∪ (b : Set E)) = motion.plane := by
    rcases motion.position old a ha ha0 b hb with hspan | hdis
    · exact hspan
    · exact False.elim (Set.disjoint_left.mp hdis hwa (intrinsicInterior_subset hwb))
  have cLP : a.card = (a.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr (motion.aJV.nonempty_of_mem_faces ha)
    omega
  have cpK : b.card = (b.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr ((motion.targets old).nonempty_of_mem_faces hb)
    omega
  have hrange : range ((↑) : fvS → E) =
      motion.coordinates.map 1 '' (a : Set E) := Subtype.range_coe.trans aM5
  have iTQ : Module.finrank ℝ
      (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E))).direction = a.card - 1 := by
    rw [direction_affineSpan]
    have h := hind.finrank_vectorSpan (n := a.card - 1)
      (show Fintype.card fvS = (a.card - 1) + 1 by
        simpa only [Fintype.card_coe] using hcard.trans cLP)
    rw [hrange] at h
    exact h
  have iTR : Module.finrank ℝ (affineSpan ℝ (b : Set E)).direction = b.card - 1 :=
    (motion.targets old).bzb hb cpK
  have hjoin : affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)) ⊔
      affineSpan ℝ (b : Set E) = motion.plane := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have hrank := AffineSubspace.kj4
    (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set E)))
    (affineSpan ℝ (b : Set E))
      (convexHull_subset_affineSpan (s := motion.coordinates.map 1 '' (a : Set E))
        (intrinsicInterior_subset hwa))
      (convexHull_subset_affineSpan (s := (b : Set E)) (intrinsicInterior_subset hwb))
  rw [hjoin, iTQ, iTR] at hrank
  exact ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, motion.eDw old b hb, hrank⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.e3a
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {face : Finset V} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qb t.Carrier E}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    {B : Qb s.Carrier E} {J : SimplicialComplex ℝ E}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary) :
    ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧
      L.space = Q '' (j '' convexHull ℝ (face : Set V) ∩ Q.source) ∩
        motion.support.space ∧
      (∀ a ∈ L.faces, a.card ≤ face.card) ∧
      ∀ a ∈ motion.aJV.faces, a ∉ motion.aH3.faces →
        convexHull ℝ (a : Set E) ⊆ L.space ∧ a.card ≤ face.card := by
  obtain ⟨L, hL, hLs, hbound⟩ := hj.gRN K hK n8 Q hQ
    motion.support motion.duA motion.cVO
  have hcover : motion.aJV.space ⊆ motion.aH3.space ∪ L.space := by
    intro z hz
    have bWP : z ∈ Q '' (j '' K₁.space ∩ Q.source) ∩ motion.support.space := by
      rw [← motion.ayU, ← motion.dux]
      exact hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, fvR⟩, hvalue⟩, c8x⟩ := bWP
    rcases hsucc.subset hx with ajL | iTP
    · left
      rw [motion.bU8, motion.ci5]
      exact ⟨⟨j x, ⟨mem_image_of_mem j ajL, fvR⟩, hvalue⟩, c8x⟩
    · right
      rw [hLs]
      exact ⟨⟨j x, ⟨mem_image_of_mem j iTP, fvR⟩, hvalue⟩, c8x⟩
  refine ⟨L, hL, hLs, hbound, ?_⟩
  intro a ha hnot
  have hsub := motion.aJV.mV9
    motion.aH3 motion.cw5 (L.adC hL).isClosed
    hcover ha hnot
  exact ⟨hsub, motion.aJV.dta
    L hL ha hsub hbound⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa V] [Qc ℝ V]
  [Qd M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem bjO.nf0
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    {Q : Qb t.Carrier V3}
    {B : Qb s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary) :
    Module.finrank ℝ motion.plane.direction = if boundary = true then 2 else 3 := by
  cases boundary with
  | false =>
    change Module.finrank ℝ motion.plane.direction = 3
    rw [motion.gVV rfl]
    rw [AffineSubspace.direction_top, finrank_top]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  | true =>
    obtain ⟨ell, hell, _, hdir, _⟩ := motion.nfX rfl
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hell
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    change Module.finrank ℝ motion.plane.direction = 2
    rw [hdir]
    omega
theorem bjO.mPD
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} {j : V → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bjO step K K₀ K₁ j Q B J U R wS boundary)
    (cwQ : ∀ c ∈ K.faces, c.card ≤ 3)
    (A : SimplicialComplex ℝ V) (bXi : ∀ c ∈ A.faces, c.card ≤ 2)
    {face old : Finset V} (n8 : face ∈ K.faces) (hold : old ∈ K.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old ∈ A.faces)
    {a b : Finset V3} (ha : a.card ≤ face.card) (hb : b.card ≤ old.card)
    (hrank : Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
          (a.card - 1) + (b.card - 1)) :
    let d := Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction)
    2 ≤ a.card ∧ 2 ≤ b.card ∧ d ≤ 1 ∧
      (boundary = true → d = 0) ∧
      ((face.card ≤ 2 ∨ old.card ≤ 2) → d = 0) ∧
      (boundary = false → 3 ≤ a.card ∨ 3 ≤ b.card) := by
  have hf3 := cwQ _ n8
  have ho3 := cwQ _ hold
  dsimp only
  cases boundary with
  | false =>
    have adH : Module.finrank ℝ motion.plane.direction = 3 := motion.nf0
    rw [adH] at hrank
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro h
      cases h
    · intro h
      rcases h with h | h <;> omega
    · intro _
      omega
  | true =>
    have adH : Module.finrank ℝ motion.plane.direction = 2 := motion.nf0
    rw [adH] at hrank
    have hf2 := bXi _ (hmarked rfl).1
    have ho2 := bXi _ (hmarked rfl).2
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro _
      omega
    · intro _
      omega
    · intro h
      cases h
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qa U] [Qc ℝ U]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qd M]
  {e : ι → Qb M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
structure c5B (t : Stage e S f r C) (K : SimplicialComplex ℝ V)
    (U : K.faces → Set t.Carrier) (R wS : Set M) (a3C : Set V) where
  map : V → t.Carrier
  bnz : e5 t.charts map K.space
  embedding : IsEmbedding (fun x : K.space => map x)
  region : MapsTo map K.space (t.projection ⁻¹' R)
  proper : ∀ x ∈ K.space,
    map x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ a3C
  mark : MapsTo map (a3C) (t.projection ⁻¹' wS)
  retained : ∀ a : K.faces, MapsTo map (convexHull ℝ (a.val : Set V)) (U a)
def c5B.move {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V} (hK : K.faces.Finite)
    {U : K.faces → Set t.Carrier} {R wS : Set M} {a3C : Set V}
    (state : c5B t K U R wS a3C)
    {Q : Qb t.Carrier E}
    {B : Qb s.Carrier E} {J : SimplicialComplex ℝ E}
    {boundary : Bool}
    (motion : bjO step K K₀ K₁ state.map Q B J U R wS boundary) :
    c5B t K U R wS a3C where
  map := motion.ambient 1 ∘ state.map
  bnz := state.bnz.cwp K hK (motion.ambient 1)
    t.cover (motion.bnz 1)
  embedding := (motion.ambient 1).isEmbedding.comp state.embedding
  region := by
    intro x hx
    change state.map x ∈ (motion.ambient 1) ⁻¹' (t.projection ⁻¹' R)
    rw [motion.region]
    exact state.region hx
  proper := by
    intro x hx
    have cW : (motion.ambient 1) ⁻¹' frontier (t.projection ⁻¹' R) =
        frontier (t.projection ⁻¹' R) := by
      rw [(motion.ambient 1).preimage_frontier, motion.region]
    exact (Set.ext_iff.mp cW (state.map x)).trans (state.proper x hx)
  mark := by
    intro x hx
    change state.map x ∈ (motion.ambient 1) ⁻¹' (t.projection ⁻¹' wS)
    rw [motion.mark]
    exact state.mark hx
  retained := motion.retained 1
end Geometry.aaU
end
section
open Set
namespace PoincareMT.aY.dO.Annuli
theorem acu1
    {E₀ E₁ X : Type*} (f₀ : E₀ → X) (f₁ : E₁ → X)
    {A₀ D₀ W₀ : Set E₀} {D₁ W₁ : Set E₁}
    (hD₀ : D₀ ⊆ A₀) (hW₀ : W₀ ⊆ D₀) (hW₁ : W₁ ⊆ D₁)
    (hi₀ : InjOn f₀ A₀)
    (htrace : D₁ ∩ f₁ ⁻¹' (f₀ '' A₀) = W₁)
    (ajN : f₀ '' W₀ = f₁ '' W₁) :
    (f₀ '' D₀) ∩ (f₁ '' D₁) = f₀ '' W₀ ∧
      ∀ (U₀ : Set E₀) (U₁ : Set E₁) (a b : E₀),
        U₀ ⊆ D₀ → U₁ ⊆ D₁ → U₀ ∩ W₀ = {a, b} →
        f₀ a ∈ f₁ '' U₁ → f₀ b ∈ f₁ '' U₁ →
        (f₀ '' U₀) ∩ (f₁ '' U₁) = {f₀ a, f₀ b} := by
  have aj9 : (f₀ '' D₀) ∩ (f₁ '' D₁) = f₀ '' W₀ := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, z, hz, hzx⟩
      have hzW : z ∈ W₁ := htrace.subset ⟨hz, ⟨x, hD₀ hx, hzx.symm⟩⟩
      exact ajN.symm.subset ⟨z, hzW, hzx⟩
    · intro y hy
      exact ⟨image_mono hW₀ hy, image_mono hW₁ (ajN.subset hy)⟩
  refine ⟨aj9, ?_⟩
  intro U₀ U₁ a b hU₀ hU₁ rP ha hb
  apply Subset.antisymm
  · rintro y ⟨⟨x, hx, rfl⟩, hy₁⟩
    obtain ⟨z, hz, hzx⟩ := aj9.subset
      ⟨⟨x, hU₀ hx, rfl⟩, image_mono hU₁ hy₁⟩
    have bcz : z = x := hi₀ (hD₀ (hW₀ hz)) (hD₀ (hU₀ hx)) hzx
    have b29 := rP.subset ⟨hx, bcz ▸ hz⟩
    rcases b29 with rfl | rfl <;> simp
  · rintro y (rfl | rfl)
    · exact ⟨⟨a, (rP.symm.subset (by simp)).1, rfl⟩, ha⟩
    · exact ⟨⟨b, (rP.symm.subset (by simp)).1, rfl⟩, hb⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli
open aef
local notation "P2" => (ℝ × ℝ)
theorem acwo
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {d q W : Set E} {a b : E}
    (hd : c8 P2 d q) (hW : c8 ℝ W {a, b})
    (hWq : W ⊆ q) (hab : a ≠ b) :
    ∃ v : E → ℝ, fF v d ∧
      ∀ x ∈ d, 0 ≤ v x ∧ v x ≤ 1 ∧ (v x = 0 ↔ x ∈ W) := by
  have hs : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨acR, p, hp, anH⟩ := cVw (-1)
  have acws : arm (-1) ⊆ bKc := fun x hx ↦ Or.inr ⟨hx.1, Or.inl hx.2⟩
  have h01 : ((0, -1) : P2) ≠ (1, -1) := by norm_num
  obtain ⟨U, hU, acwt, acwu⟩ := hs.bG2 acR acws h01
  obtain ⟨V, hV, hWV, acwv⟩ := hd.bG2 hW hWq hab
  obtain ⟨w, hw, hw0, hw1⟩ := hW.aDH hab
  let r := w.symm.trans p
  have hr : r.f8 := hw.symm.trans hp
  have hra : (r ⟨a, hW.1 (by simp)⟩ : P2) = (0, -1) := by
    have ha : (⟨a, hW.1 (by simp)⟩ : W) = w 0 := Subtype.ext hw0.symm
    simp only [ha, r, Homeomorph.trans_apply, w.symm_apply_apply, anH]
    rfl
  have hrb : (r ⟨b, hW.1 (by simp)⟩ : P2) = (1, -1) := by
    have hb : (⟨b, hW.1 (by simp)⟩ : W) = w 1 := Subtype.ext hw1.symm
    simp only [hb, r, Homeomorph.trans_apply, w.symm_apply_apply, anH]
    rfl
  have hd' : c8 P2 d (V ∪ W) := by rw [union_comm, hWV]; exact hd
  have hs' : c8 P2 source (U ∪ arm (-1)) := by rw [union_comm, acwt]; exact hs
  obtain ⟨H, hH, _, _, hHW⟩ := kfa hd' hs' hV hW hU
    (by rw [inter_comm]; exact acwv) (by rw [inter_comm]; exact acwu) r hr hra hrb
  obtain ⟨f, hf, hHf⟩ := hH
  let height : P2 →ᴬ[ℝ] ℝ :=
    (1 / 2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ P2 1)
  refine ⟨height ∘ f, hf.postcomp height, ?_⟩
  intro x hx
  have aq1 := (H ⟨x, hx⟩).property.2
  have rBn := hHW ⟨x, hx⟩
  rw [hHf] at aq1 rBn
  change -1 ≤ (f x).2 ∧ (f x).2 ≤ 1 at aq1
  have hfx := (H ⟨x, hx⟩).property.1
  rw [hHf] at hfx
  have acww : x ∈ W ↔ (f x).2 = -1 := by
    simpa only [arm, mem_prod, mem_singleton_iff, hfx, true_and] using rBn
  change 0 ≤ (1 / 2 : ℝ) * ((f x).2 + 1) ∧
    (1 / 2 : ℝ) * ((f x).2 + 1) ≤ 1 ∧
    ((1 / 2 : ℝ) * ((f x).2 + 1) = 0 ↔ x ∈ W)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [acww]
  constructor <;> intro h <;> linarith
end PoincareMT.aY.dO.Annuli
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli
theorem nfG
    {E Y X : Type*} [Qd E] [Qd Y]
    {S : Set E} {T : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X}
    (hvalue : ∀ x : S, f x = g (H x)) : f '' S = g '' T := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, (hvalue ⟨x, hx⟩).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
    simpa only [H.apply_symm_apply] using hvalue (H.symm ⟨y, hy⟩)
def rBt
    {E Y X : Type*} [Qd E] [Qd Y]
    {S : Set E} {T : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X} (A : Set X)
    (hvalue : ∀ x : S, f x = g (H x)) :
    (S ∩ f ⁻¹' A : Set E) ≃ₜ (T ∩ g ⁻¹' A : Set Y) where
  toFun x := ⟨H ⟨x, x.property.1⟩, (H ⟨x, x.property.1⟩).property,
    by change g (H ⟨x, x.property.1⟩) ∈ A; rw [← hvalue]; exact x.property.2⟩
  invFun y := ⟨H.symm ⟨y, y.property.1⟩, (H.symm ⟨y, y.property.1⟩).property,
    by change f (H.symm ⟨y, y.property.1⟩) ∈ A; rw [hvalue, H.apply_symm_apply]; exact y.property.2⟩
  left_inv x := Subtype.ext (congrArg (fun z : S ↦ (z : E))
    (H.symm_apply_apply ⟨x, x.property.1⟩))
  right_inv y := Subtype.ext (congrArg (fun z : T ↦ (z : Y))
    (H.apply_symm_apply ⟨y, y.property.1⟩))
  continuous_toFun := (continuous_subtype_val.comp
    (H.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
theorem rA3
    {E Y X : Type*} [Qd E] [Qd Y]
    {S : Set E} {T : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X} (A : Set X)
    (hvalue : ∀ x : S, f x = g (H x)) :
    Nat.card (ConnectedComponents (S ∩ f ⁻¹' A : Set E)) =
      Nat.card (ConnectedComponents (T ∩ g ⁻¹' A : Set Y)) := by
  let D := rBt H A hvalue
  let C := D.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    have aiS : D ⁻¹' {y} = {D.symm y} := by
      ext x
      exact D.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton
  exact Nat.card_congr C.toEquiv
theorem rA2
    {E Y X : Type*} [Qd E] [Qd Y]
    {S Q : Set E} {T P : Set Y} (H : S ≃ₜ T) {f : E → X} {g : Y → X} {A : Set X}
    (hvalue : ∀ x : S, f x = g (H x))
    (hmark : ∀ x : S, (H x : Y) ∈ P ↔ (x : E) ∈ Q)
    (nZ : ∀ x : (T ∩ g ⁻¹' A : Set Y), ∃ y : (T ∩ g ⁻¹' A : Set Y),
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : Y) ∈ P) :
    ∀ x : (S ∩ f ⁻¹' A : Set E), ∃ y : (S ∩ f ⁻¹' A : Set E),
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ (y : E) ∈ Q := by
  let D := rBt H A hvalue
  let C := D.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y ↦ by
    have aiS : D ⁻¹' {y} = {D.symm y} := by
      ext x
      exact D.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton
  have hC (x : (S ∩ f ⁻¹' A : Set E)) :
      C (ConnectedComponents.mk x) = ConnectedComponents.mk (D x) := rfl
  intro x
  obtain ⟨y, hxy, hyP⟩ := nZ (D x)
  refine ⟨D.symm y, C.injective ?_, ?_⟩
  · rw [hC, hC, D.apply_symm_apply]
    exact hxy
  · apply (hmark ⟨D.symm y, (D.symm y).property.1⟩).mp
    change (D (D.symm y) : Y) ∈ P
    rwa [D.apply_symm_apply]
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry Topology
namespace PoincareMT.aY.aIt
open Classical in
theorem gR5
    {E F X : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    {S : Set E} {T : Set F} {f : E → X} {g : F → X} {Q : Set E} {R : Set F}
    (C : aIt S T f g R)
    (D : aIt T S g f Q) :
    ∃ c : D.right.lJ.pZ.ConnectedComponent ≃
        C.right.lJ.pZ.ConnectedComponent,
      ∀ i, f '' D.pieces i = g '' C.pieces (c i) := by
  classical
  let H := (Homeomorph.setCongr (D.bcY.trans C.rzG.symm)).trans C.matching
  have cCZ (x : D.right.space) : f x = g (H x) :=
    C.acpK ⟨x,(D.bcY.trans C.rzG.symm).subset x.property⟩
  let K := H.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    have aiS : H ⁻¹' {y} = {H.symm y} := by
      ext x
      exact H.toEquiv.eq_symm_apply.symm
    rw [aiS]
    exact isConnected_singleton
  let c := D.intrinsic.symm.trans (K.toEquiv.trans C.intrinsic)
  have hvalue (x : D.right.space) :
      C.intrinsic (ConnectedComponents.mk (H x)) =
        c (D.intrinsic (ConnectedComponents.mk x)) := by
    simp only [c,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  have hmem (x : D.right.space) (i) : (x : E) ∈ D.pieces i ↔
      (H x : F) ∈ C.pieces (c i) := by
    rw [←D.fyH,←C.fyH,hvalue,c.injective.eq_iff]
  refine ⟨c,fun i => ?_⟩
  apply Subset.antisymm
  · rintro z ⟨x,hx,rfl⟩
    have hxD : x ∈ D.right.space := D.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩)
    exact ⟨H ⟨x,hxD⟩,(hmem ⟨x,hxD⟩ i).mp hx,(cCZ ⟨x,hxD⟩).symm⟩
  · rintro z ⟨y,hy,rfl⟩
    have hyC : y ∈ C.right.space := C.cover.symm.subset (mem_iUnion.mpr ⟨c i,hy⟩)
    have hpre : (H.symm ⟨y,hyC⟩ : E) ∈ D.pieces i := by
      apply (hmem (H.symm ⟨y,hyC⟩) i).mpr
      simpa only [H.apply_symm_apply] using hy
    refine ⟨H.symm ⟨y,hyC⟩,hpre,?_⟩
    simpa only [H.apply_symm_apply] using cCZ (H.symm ⟨y,hyC⟩)
end PoincareMT.aY.aIt
end
section
open Set Geometry SignType
namespace PoincareMT.aY.dO.Annuli.aqN
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
theorem acjV
    (h : Qb C3 C3)
    (hh : h ∈ jz C3)
    (hpair : ∀ z ∈ h.source, (h z).2 = 0 ↔ z.2 = 0)
    (A : P2 ≃ᴬ[ℝ] P2)
    (azZ : ∀ z ∈ h.source, z.2 = 0 → h z = (A z.1, 0))
    (p : {p : P2 // (p, (0 : ℝ)) ∈ h.source}) :
    aIV h hh ⟨(p, 0), p.property⟩ =
      SignType.sign (LinearMap.det A.toContinuousAffineMap.toAffineMap.linear) *
        amA.e3I h hpair p := by
  let s := amA.e3I h hpair p
  obtain ⟨hs, U, hU, hpU, hUs, hsign⟩ :=
    amA.gV6 h hpair p
  change s ≠ 0 at hs
  let c : ℝ := SignType.cast s
  have rxv : SignType.sign c = s := by
    cases hs' : s <;> norm_num [c, hs', SignType.cast, sign_apply]
  have e5m : c * c = 1 := by
    cases hs' : s with
    | zero => exact False.elim (hs hs')
    | neg => norm_num [c, hs', SignType.cast]
    | pos => norm_num [c, hs', SignType.cast]
  have gMo : s * s = 1 := mul_inv_cancel₀ hs
  let ell : C3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap
  let m : C3 →ᴬ[ℝ] ℝ := c • ell
  let n : C3 := (0, 1)
  let n' : C3 := (0, c)
  let B : C3 →ᴬ[ℝ] C3 := A.toContinuousAffineMap.prodMap
    (ContinuousAffineMap.const ℝ ℝ 0)
  let r := h.restr U
  have hr : r ∈ jz C3 := closedUnderRestriction' hh hU
  have hpr : ((p : P2), (0 : ℝ)) ∈ r.source :=
    ⟨p.property, by simpa only [hU.interior_eq] using hpU⟩
  have kH : ∀ z ∈ r.source, 0 ≤ m (r z) ↔ 0 ≤ ell z := by
    intro z hz
    have heq : SignType.sign (c * (h z).2) = SignType.sign z.2 := by
      rw [sign_mul, rxv, hsign z (interior_subset hz.2),
        ← mul_assoc, gMo, one_mul]
    exact (sign_nonneg_iff).symm.trans
      ((congrArg (fun a : SignType => 0 ≤ a) heq).to_iff.trans
        sign_nonneg_iff)
  have hB : ∀ z, ell z = 0 → m (B z) = 0 := by
    intro z _
    change c * 0 = 0
    exact mul_zero _
  have hBi : InjOn B {z | ell z = 0} := by
    intro z hz w hw heq
    apply Prod.ext
    · exact A.injective (congrArg Prod.fst heq)
    · exact hz.trans hw.symm
  have hlocal := rgO r hr ell m n n' B
    (by rfl) (by exact e5m) hB hBi kH
    (fun z hz hz0 => azZ z hz.1 hz0) ⟨(p, 0), hpr⟩ rfl
  have aj7 : (du2 ell n n' B).toAffineMap.linear =
      LinearMap.prodMap A.toContinuousAffineMap.toAffineMap.linear
        (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    apply LinearMap.ext
    intro z
    change (du2 ell n n' B).contLinear z = _
    have hv := (du2 ell n n' B).contLinear_map_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at hv
    rw [hv]
    simp [m2T, ell, n, n', B, sub_eq_add_neg]
    constructor
    · simpa [vsub_eq_sub, sub_eq_add_neg] using
        (A.toContinuousAffineMap.contLinear_map_vsub z.1 0).symm
    · exact mul_comm _ _
  rw [aj7, LinearMap.det_prodMap, LinearMap.det_ring] at hlocal
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
    sign_mul, rxv] at hlocal
  exact (kl0 h hh hU ⟨(p, 0), hpr⟩).symm.trans hlocal
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aqN
theorem rew
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {s q d b u : Set E} {a z : E} {g : E → E}
    (hs : c8 (ℝ × ℝ) s q)
    (hd : c8 (ℝ × ℝ) d b) (hds : d ⊆ s)
    (hu : c8 ℝ u {a,z}) (hub : u ⊆ b) (huq : u ⊆ q) (haz : a ≠ z)
    (kS : ∀ x ∈ d, x ∈ q ↔ x ∈ u)
    (hg : fF g d) (hgi : InjOn g d) (hgs : MapsTo g d s)
    (hfix : EqOn g id u) (iWs : ∀ x ∈ d, g x ∈ q ↔ x ∈ u) :
    ∃ H : s ≃ₜ s, H.f8 ∧
      (∀ x : d, (H ⟨x,hds x.property⟩ : E) = g x) ∧
      (∀ x : s, (x : E) ∈ q → H x = x) ∧
      (∀ x : s, (x : E) ∈ d ↔ (H x : E) ∈ g '' d) := by
  obtain ⟨w,hw,fq,huw⟩ := hd.bG2 hu hub haz
  have hud : u ⊆ d := hub.trans hd.1
  have hwd : w ⊆ d := subset_union_right.trans (fq.subset.trans hd.1)
  have kZ : w \ {a,z} ⊆ s \ q := by
    intro x hx
    refine ⟨hds (hwd hx.1),?_⟩
    intro hxq
    exact hx.2 (huw.subset ⟨(kS x (hwd hx.1)).mp hxq,hx.1⟩)
  have hgu : g '' u = u := by
    rw [image_congr hfix,image_id]
  have hga : g a = a := hfix (hu.1 (by simp))
  have hgz : g z = z := hfix (hu.1 (by simp))
  have hD : c8 (ℝ × ℝ) (g '' d) (u ∪ g '' w) := by
    have hh := hd.image hg hgi
    rwa [← fq,image_union,hgu] at hh
  have hW : c8 ℝ (g '' w) {a,z} := by
    have hh := hw.aqT hg hwd hgi
    rwa [image_pair,hga,hgz] at hh
  have bwM : (g '' w) \ {a,z} ⊆ s \ q := by
    rintro x ⟨⟨y,hy,rfl⟩,hne⟩
    refine ⟨hgs (hwd hy),?_⟩
    intro hxq
    have hyu := (iWs y (hwd hy)).mp hxq
    have cRA : y ∈ ({a,z} : Set E) := huw.subset ⟨hyu,hy⟩
    exact hne ((hfix hyu).symm ▸ cRA)
  obtain ⟨G,hG,axV⟩ := hg.akI hgi
  have dvy (x : d) : (x : E) ∈ u ↔ (G x : E) ∈ u := by
    rw [axV]
    exact (hgi.mem_image_iff hud x.property).symm.trans (by rw [hgu])
  have c56 (x : d) : (x : E) ∈ w ↔ (G x : E) ∈ g '' w := by
    rw [axV]
    exact (hgi.mem_image_iff hwd x.property).symm
  have hid {v r : Set E} (hv : c8 ℝ v r) :
      fF (id : E → E) v := by
    obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKv,_⟩,_⟩,_⟩ := hv
    exact ⟨K,hK,hKv,K.wY (ContinuousAffineMap.id ℝ E)⟩
  obtain ⟨v,hv,hq,_⟩ := hs.bG2 hu huq haz
  have hidq : (Homeomorph.refl q).f8 := by
    refine ⟨id,?_,fun _ => rfl⟩
    rw [← hq]
    exact bJZ (hid hu) (hid hv)
  obtain ⟨H,hH,hHd,hHq,hmem,_⟩ := hs.kdH hs
    (fq.symm ▸ hd) hds hD (image_subset_iff.mpr hgs)
    hu huq hw haz kZ hu huq hW haz bwM G hG dvy c56
    (Homeomorph.refl q) hidq (by
      intro x
      exact (axV ⟨x,hud x.property⟩).trans (hfix x.property) |>.symm)
  refine ⟨H,hH,?_,?_,hmem⟩
  · intro x
    exact (congrArg Subtype.val (hHd x)).trans (axV x)
  · intro x hx
    exact hHq ⟨x,hx⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.e5p
theorem acmw
    {E F X ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    [Qd X] [T2Space X]
    {e : ι → Qb X (Fin 3 → ℝ)}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz (Fin 3 → ℝ))
    {s q : Set E} {c r : Set F}
    (hs : c8 (ℝ × ℝ) s q)
    (hc : c8 (ℝ × ℝ) c r)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKq : K.space = q)
    {f : E → X} {g : F → X}
    (hf : e5 e f q) (hfi : InjOn f q)
    (hg : e5 e g c) (hgi : InjOn g c)
    (himage : f '' q = g '' r) :
    ∃ k : E → X, e5 e k s ∧ InjOn k s ∧
      k '' s = g '' c ∧ EqOn k f q := by
  classical
  let : CompactSpace c := isCompact_iff_compactSpace.mp hc.isCompact
  let : CompactSpace q := isCompact_iff_compactSpace.mp
    (hKq ▸ K.adC hK)
  let gc : c → g '' c := fun z => ⟨g z, mem_image_of_mem g z.property⟩
  have hgc : Function.Bijective gc := by
    constructor
    · intro x y h
      exact Subtype.ext (hgi x.property y.property (congrArg Subtype.val h))
    · rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  let G : c ≃ₜ g '' c :=
    (show Continuous (Equiv.ofBijective gc hgc) from
      hg.continuousOn.domRestrict.subtype_mk _).homeoOfEquivCompactToT2
  have hmem (z : E) (hz : z ∈ q) : f z ∈ g '' c :=
    image_mono hc.1 (himage.subset (mem_image_of_mem f hz))
  let u : E → F := fun z => if hz : z ∈ q then G.symm ⟨f z, hmem z hz⟩ else 0
  have aw6 (z : q) : u z = (G.symm ⟨f z, hmem z z.property⟩ : F) := dif_pos z.property
  have hug (z : E) (hz : z ∈ q) : g (u z) = f z := by
    rw [aw6 ⟨z, hz⟩]
    exact congrArg Subtype.val (G.apply_symm_apply ⟨f z, hmem z hz⟩)
  have azI : MapsTo u q c := by
    intro z hz
    rw [aw6 ⟨z, hz⟩]
    exact (G.symm ⟨f z, hmem z hz⟩).property
  have c9V : ContinuousOn u q := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (G.symm.continuous.comp
      (hf.continuousOn.domRestrict.subtype_mk _))).congr (fun z => (aw6 z).symm)
  have krJ : MapsTo u q r := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := himage.subset (mem_image_of_mem f hz)
    exact hgi (azI hz) (hc.1 hy) ((hug z hz).trans hyz.symm) ▸ hy
  let ur : q → r := fun z => ⟨u z, krJ z.property⟩
  have hur : Function.Bijective ur := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply hfi x.property y.property
      exact (hug x x.property).symm.trans
        ((congrArg g (congrArg Subtype.val h)).trans (hug y y.property))
    · intro y
      obtain ⟨x, hx, hxy⟩ := himage.symm.subset (mem_image_of_mem g y.property)
      exact ⟨⟨x, hx⟩, Subtype.ext
        (hgi (azI hx) (hc.1 y.property) ((hug x hx).trans hxy))⟩
  let cdu : q ≃ₜ r :=
    (show Continuous (Equiv.ofBijective ur hur) from
      c9V.domRestrict.subtype_mk _).homeoOfEquivCompactToT2
  have cEn : fF u q := by
    have hgu : e5 e (g ∘ u) q := hf.congr (fun z hz => (hug z hz).symm)
    exact hKq ▸ hg.a4T lV hgi K hK
      (hKq.symm ▸ c9V) (hKq.symm ▸ azI) (hKq.symm ▸ hgu)
  have aRy : cdu.f8 := ⟨u, cEn, fun _ => rfl⟩
  obtain ⟨H, hH, fq, _⟩ := hs.exists_extension hc cdu aRy
  obtain ⟨v, hv, atL⟩ := hH
  have aBr : MapsTo v s c := by
    intro z hz
    rw [← atL ⟨z, hz⟩]
    exact (H ⟨z, hz⟩).property
  refine ⟨g ∘ v, ?_, ?_, ?_, ?_⟩
  · obtain ⟨L, hL, hLs, q7⟩ := hv
    exact hLs ▸ hg.afH L hL ⟨L, hL, rfl, q7⟩
      (fun z hz => aBr (hLs.subset hz))
  · intro x hx y hy hxy
    apply congrArg Subtype.val (H.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) _)
    exact Subtype.ext ((atL ⟨x, hx⟩).trans
      ((hgi (aBr hx) (aBr hy) hxy).trans (atL ⟨y, hy⟩).symm))
  · rw [image_comp]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact aBr hz
    · intro hy
      exact ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property,
        (atL _).symm.trans (congrArg Subtype.val (H.apply_symm_apply ⟨y, hy⟩))⟩
  · intro z hz
    change g (v z) = f z
    have h := congrArg Subtype.val (fq ⟨z, hz⟩)
    have hvu : v z = u z := (atL ⟨z, hs.1 hz⟩).symm.trans h
    rw [hvu, hug z hz]
end PoincareMT.aY.dO.Annuli.e5p
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [Qe ι]
theorem acCL (h : ι → E → ℝ)
    {b : Set E} {r d : ι → Set E} {a z : ι → E} (T : Finset ι)
    {x : E} (hx : x ∈ b) :
    aWP (ι := ι) x ∈ d0Q h b r d a z T ↔
      ∀ i ∈ T, x ∈ d i → x = a i ∨ x = z i := by
  constructor
  · intro hp i hi hxi
    by_contra hne
    apply hp.2
    refine mem_iUnion₂.mpr ⟨i, hi, ⟨x, hxi, rfl⟩, ?_⟩
    rintro (heq | heq)
    · exact hne (Or.inl (fyV heq))
    · exact hne (Or.inr (fyV heq))
  · intro hall
    refine ⟨Or.inl ⟨x, hx, rfl⟩, ?_⟩
    intro hp
    obtain ⟨i, hi, ⟨y, hy, hyx⟩, hne⟩ := mem_iUnion₂.mp hp
    have hyx' := fyV hyx
    subst y
    rcases hall i hi hy with heq | heq
    · exact hne (Or.inl (congrArg (aWP (ι := ι)) heq))
    · exact hne (Or.inr (congrArg (aWP (ι := ι)) heq))
theorem nhd (h : ι → E → ℝ)
    {b : Set E} {u r d : ι → Set E} {a z : ι → E}
    (hru : ∀ i, r i ⊆ u i)
    (hzero : ∀ i x, x ∈ u i → (h i x = 0 ↔ x ∈ d i))
    (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (T : Finset ι) {i : ι} (hi : i ∈ T) {x : E} (hx : x ∈ r i) :
    a1b h i x ∈ d0Q h b r d a z T ↔
      x ∈ d i → x = a i ∨ x = z i := by
  constructor
  · intro hp hxd
    have heq := (dKw h i x x).mpr
      ⟨rfl, (hzero i x (hru i hx)).mpr hxd⟩
    by_contra hne
    apply hp.2
    refine mem_iUnion₂.mpr ⟨i, hi, ⟨x, hxd, heq.symm⟩, ?_⟩
    rintro (ha | hz)
    · exact hne (Or.inl (congrArg Prod.fst ha))
    · exact hne (Or.inr (congrArg Prod.fst hz))
  · intro hall
    refine ⟨Or.inr (mem_iUnion₂.mpr ⟨i, hi, x, hx, rfl⟩), ?_⟩
    intro hp
    obtain ⟨j, hj, ⟨y, hy, hyx⟩, hne⟩ := mem_iUnion₂.mp hp
    obtain ⟨hxy, hzero'⟩ := (dKw h i x y).mp hyx.symm
    subst y
    have hxd := (hzero i x (hru i hx)).mp hzero'
    by_cases hij : i = j
    · subst j
      rcases hall hxd with hxa | hxz
      · exact hne (Or.inl (hyx.symm.trans (congrArg (aWP (ι := ι)) hxa)))
      · exact hne (Or.inr (hyx.symm.trans (congrArg (aWP (ι := ι)) hxz)))
    · exact Set.disjoint_left.mp (hdis hij) hxd hy
theorem acCx (h : ι → E → ℝ)
    {b : Set E} {u r d : ι → Set E} {a z : ι → E}
    (hru : ∀ i, r i ⊆ u i)
    (hzero : ∀ i x, x ∈ u i → (h i x = 0 ↔ x ∈ d i))
    (hdis : Pairwise (fun i j ↦ Disjoint (d i) (d j)))
    (T : Finset ι) {i : ι} (hi : i ∈ T) {c : Set E}
    (hcr : c ⊆ r i) (hcd : c ∩ d i ⊆ {a i, z i}) :
    a1b h i '' c ⊆ d0Q h b r d a z T := by
  rintro p ⟨x, hx, rfl⟩
  exact (nhd h hru hzero hdis T hi (hcr hx)).mpr
    (fun hxd ↦ hcd ⟨hx, hxd⟩)
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY.ash
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qe E] (K : SimplicialComplex ℝ E)
theorem acB3 {e : Finset E}
    (hcount : {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    {s t : Triangle K} (hne : s ≠ t) (hes : e ⊆ s.val) (het : e ⊆ t.val) :
    ∀ u : Triangle K, e ⊆ u.val ↔ u = s ∨ u = t := by
  obtain ⟨a, b, hab, hinv⟩ := Set.ncard_eq_two.mp hcount
  have hs : s.val = a ∨ s.val = b := by
    have hmem : s.val ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t} :=
      ⟨s.property.1, s.property.2, hes⟩
    rwa [hinv] at hmem
  have ht : t.val = a ∨ t.val = b := by
    have hmem : t.val ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t} :=
      ⟨t.property.1, t.property.2, het⟩
    rwa [hinv] at hmem
  intro u
  constructor
  · intro heu
    have hu : u.val = a ∨ u.val = b := by
      have hmem : u.val ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t} :=
        ⟨u.property.1, u.property.2, heu⟩
      rwa [hinv] at hmem
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rcases hu with hu | hu
    all_goals first
      | exact Or.inl (Subtype.ext (hu.trans hs.symm))
      | exact Or.inr (Subtype.ext (hu.trans ht.symm))
      | exact (hne (Subtype.ext (hs.trans ht.symm))).elim
  · rintro (rfl | rfl)
    · exact hes
    · exact het
end PoincareMT.aY.ash
end
section
open Set Geometry
namespace PoincareMT.aY.dO
private theorem rv0
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {D T U W Z : Set E} {a b : E}
    (hD : c8 (ℝ × ℝ) D (U ∪ W))
    (hT : c8 (ℝ × ℝ) T (U ∪ Z))
    (hU : c8 ℝ U {a, b})
    (hUW : U ∩ W = {a, b}) (hUZ : U ∩ Z = {a, b})
    (q : W ≃ₜ Z) (hq : q.f8)
    (rP : ∀ x : W, (x : E) ∈ ({a, b} : Set E) → (q x : E) = x) :
    ∃ H : D ≃ₜ T, H.f8 ∧
      (∀ x : U, (H ⟨x, hD.1 (Or.inl x.property)⟩ : E) = x) ∧
      (∀ x : W, (H ⟨x, hD.1 (Or.inr x.property)⟩ : E) = q x) := by
  have acge := hU
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKU, _⟩, _⟩, _⟩ := acge
  have hid : (Homeomorph.refl U).f8 :=
    ⟨id, ⟨K, hK, hKU, K.wY (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  have adq (x : U) : (x : E) ∈ W ↔ ((Homeomorph.refl U) x : E) ∈ Z := by
    constructor
    · intro hx
      exact (hUZ.symm.subset (hUW.subset ⟨x.property, hx⟩)).2
    · intro hx
      exact (hUW.symm.subset (hUZ.subset ⟨x.property, hx⟩)).2
  obtain ⟨F, hF, hFU, hFW⟩ := Homeomorph.a8h
    (Homeomorph.refl U) q hid hq adq (fun x hxU hxW =>
      (rP ⟨x, hxW⟩ (hUW.subset ⟨hxU, hxW⟩)).symm)
  obtain ⟨H, hH, hHF, _⟩ := hD.exists_extension hT F hF
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    exact (congrArg (fun y : T => (y : E)) (hHF ⟨x, Or.inl x.property⟩)).trans (hFU x)
  · intro x
    exact (congrArg (fun y : T => (y : E)) (hHF ⟨x, Or.inr x.property⟩)).trans (hFW x)
theorem ncv
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {S Q W Z : Set E} {a b : E}
    (hS : c8 (ℝ × ℝ) S Q)
    (hW : c8 ℝ W {a, b})
    (hZ : c8 ℝ Z {a, b})
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (bNl : W \ {a, b} ⊆ S \ Q)
    (ci0 : Z \ {a, b} ⊆ S \ Q)
    (q : W ≃ₜ Z) (hq : q.f8)
    (rP : ∀ x : W, (x : E) ∈ ({a, b} : Set E) → (q x : E) = x) :
    ∃ H : S ≃ₜ S, H.f8 ∧ H.symm.f8 ∧
      (∀ x : S, (x : E) ∈ Q → H x = x) ∧
      (∀ (x : W) (hx : (x : E) ∈ S), (H ⟨x, hx⟩ : E) = q x) ∧
      ∀ x : S, (x : E) ∈ W ↔ (H x : E) ∈ Z := by
  obtain ⟨U, V, hU, hV, hUV, cpE⟩ := hS.b3g ha hb hab
  have kq4 {L A : Set E} (hL : c8 ℝ L {a, b})
      (hA : c8 ℝ A {a, b}) (hAQ : A ⊆ Q)
      (kZ : L \ {a, b} ⊆ S \ Q) : A ∩ L = {a, b} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact (kZ ⟨hx.2, hn⟩).2 (hAQ hx.1)
    · exact fun x hx => ⟨hA.1 hx, hL.1 hx⟩
  have hUQ : U ⊆ Q := subset_union_left.trans hUV.subset
  have hVQ : V ⊆ Q := subset_union_right.trans hUV.subset
  obtain ⟨D₀, D₁, hD₀, hD₁, iPg, e1L, _, _⟩ :=
    hS.ciP hU hV hW hab cpE.subset hUV bNl
  obtain ⟨T₀, T₁, hT₀, hT₁, iX4, es9, _, _⟩ :=
    hS.ciP hU hV hZ hab cpE.subset hUV ci0
  obtain ⟨H₀, hH₀, hH₀U, nc1⟩ := rv0 hD₀ hT₀ hU
    (kq4 hW hU hUQ bNl) (kq4 hZ hU hUQ ci0)
    q hq rP
  have rv1 : c8 (ℝ × ℝ) D₁ (V ∪ W) := by
    simpa only [union_comm] using hD₁
  have hT₁' : c8 (ℝ × ℝ) T₁ (V ∪ Z) := by
    simpa only [union_comm] using hT₁
  obtain ⟨H₁, hH₁, hH₁V, hH₁W⟩ := rv0 rv1 hT₁' hV
    (kq4 hW hV hVQ bNl) (kq4 hZ hV hVQ ci0)
    q hq rP
  have hW₀ : W ⊆ D₀ := subset_union_right.trans hD₀.1
  have hZ₀ : Z ⊆ T₀ := subset_union_right.trans hT₀.1
  have a4Y (x : W) : H₀ ⟨x, hW₀ x.property⟩ = ⟨q x, hZ₀ (q x).property⟩ :=
    Subtype.ext (nc1 x)
  have adq (x : D₀) : (x : E) ∈ D₁ ↔ (H₀ x : E) ∈ T₁ := by
    have hw := H₀.aH0 q hW₀ hZ₀ a4Y x
    constructor
    · intro hx
      exact (es9.symm.subset (hw.mp (e1L.subset ⟨x.property, hx⟩))).2
    · intro hx
      exact (e1L.symm.subset (hw.mpr (es9.subset ⟨(H₀ x).property, hx⟩))).2
  obtain ⟨G, hG, hG₀, hG₁⟩ := Homeomorph.a8h H₀ H₁ hH₀ hH₁
    adq (by
      intro x hx₀ hx₁
      have hxW := e1L.subset ⟨hx₀, hx₁⟩
      exact (nc1 ⟨x, hxW⟩).trans (hH₁W ⟨x, hxW⟩).symm)
  let H : S ≃ₜ S := (Homeomorph.setCongr iPg.symm).trans
    (G.trans (Homeomorph.setCongr iX4))
  have hH : H.f8 := hG.setCongr iPg iX4
  have aas (x : W) (hx : (x : E) ∈ S) : (H ⟨x, hx⟩ : E) = q x :=
    (hG₀ ⟨x, hW₀ x.property⟩).trans (nc1 x)
  have hWS : W ⊆ S := hW₀.trans (subset_union_left.trans iPg.subset)
  have hZS : Z ⊆ S := hZ₀.trans (subset_union_left.trans iX4.subset)
  refine ⟨H, hH, hH.symm, ?_, aas, ?_⟩
  · intro x hx
    apply Subtype.ext
    rcases hUV.symm.subset hx with hxU | hxV
    · exact (hG₀ ⟨x, hD₀.1 (Or.inl hxU)⟩).trans (hH₀U ⟨x, hxU⟩)
    · exact (hG₁ ⟨x, rv1.1 (Or.inl hxV)⟩).trans (hH₁V ⟨x, hxV⟩)
  · exact H.aH0 q hWS hZS (fun x => Subtype.ext (aas x _))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "V" => (ℝ × ℝ)
local notation "Z" => ((Prod.snd : V → ℝ) ⁻¹' ({0} : Set ℝ))
theorem acdp
    {ι : Type*} [Finite ι] (W : ι → Set V) (a b : ι → V) {D C : Set V}
    (hW : ∀ i, c8 ℝ (W i) {a i, b i})
    (hne : ∀ i, a i ≠ b i)
    (cW : ∀ i, W i ∩ frontier D = {a i, b i}) (hWD : ∀ i, W i ⊆ D)
    (j4 : ∀ x ∈ D, 0 ≤ x.2) (bJ2 : D ∩ Z ⊆ frontier D)
    (hdis : Pairwise fun i j => Disjoint (W i) (W j))
    (seed : ι) (ncq : a seed ∈ Z ∧ b seed ∈ Z)
    (hC : Convex ℝ C) (aqD : W seed ⊆ C) (hCD : C ⊆ D) :
    ∃ (i : ι) (u v : V) (B : Set V), u.1 < v.1 ∧ {u, v} = ({a i, b i} : Set V) ∧
      c8 V B (W i ∪ segment ℝ u v) ∧ Ql B ∧ B ⊆ C ∧
      B ∩ Z = segment ℝ u v ∧ B ∩ (⋃ j, W j) = W i ∧
      (⋃ j, W j) ∩ segment ℝ u v = {u, v} := by
  classical
  let J := {i : ι // a i ∈ Z ∧ b i ∈ Z}
  have aj4 (i : J) : ∃ u v : V, u.1 < v.1 ∧
      ({u, v} : Set V) = {a i.val, b i.val} := by
    have hf : (a i.val).1 ≠ (b i.val).1 := fun h =>
      hne i.val (Prod.ext h (i.property.1.trans i.property.2.symm))
    rcases lt_or_gt_of_ne hf with h | h
    · exact ⟨a i.val, b i.val, h, rfl⟩
    · exact ⟨b i.val, a i.val, h, by rw [pair_comm]⟩
  choose u v huv aqI using aj4
  have hball (i : J) : c8 ℝ (W i.val) {u i, v i} :=
    (aqI i).symm ▸ hW i.val
  have mJ (i : J) : W i.val ∩ Z = {u i, v i} := by
    rw [aqI i]
    apply Subset.antisymm
    · exact fun x hx => (cW i.val).subset ⟨hx.1, bJ2 ⟨hWD i.val hx.1, hx.2⟩⟩
    · intro x hx
      refine ⟨(hW i.val).1 hx, ?_⟩
      rcases hx with hx | hx
      · exact hx.symm ▸ i.property.1
      · exact hx.symm ▸ i.property.2
  have acdq : Pairwise fun i j : J => Disjoint (W i.val) (W j.val) :=
    fun i j hij => hdis (fun h => hij (Subtype.ext h))
  obtain ⟨i, B, hB, hcompact, hBC, cpN, acdr, _, n, P, hP, hi, hPu, fq, hBP⟩ :=
    acds (fun i : J => W i.val) u v hball huv
      (fun i x hx => j4 x (hWD i.val hx)) mJ acdq ⟨seed, ncq⟩ hC aqD
  have hBD : B ⊆ D := hBC.trans hCD
  have dI0 : B ∩ (⋃ j, W j) = W i.val := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxW⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxW
      by_cases hj : a j ∈ Z ∧ b j ∈ Z
      · exact acdr.subset ⟨hxB, mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩⟩
      · have hij : i.val ≠ j := by
          intro h
          exact hj (h ▸ i.property)
        have kO := P.acdt
          hP hi hPu fq (hball i) (mJ i) (huv i) (hW j) (cW j) (hWD j)
          j4 bJ2 (hBP ▸ hBD) (hdis hij) hj
        exact (disjoint_left.mp kO (hBP ▸ hxB) hxj).elim
    · intro x hx
      exact ⟨hB.1 (Or.inl hx), mem_iUnion.mpr ⟨i.val, hx⟩⟩
  refine ⟨i.val, u i, v i, B, huv i, aqI i, hB, hcompact, hBC, cpN, dI0, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hxW, aPP⟩
    have hxB := hB.1 (Or.inr aPP)
    have bSi := (cpN.symm.subset aPP).2
    exact (mJ i).subset ⟨dI0.subset ⟨hxB, hxW⟩, bSi⟩
  · intro x hx
    refine ⟨mem_iUnion.mpr ⟨i.val, (hball i).1 hx⟩, ?_⟩
    rcases hx with hx | hx
    · rw [hx]
      exact left_mem_segment ℝ _ _
    · rw [hx]
      exact right_mem_segment ℝ _ _
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abRs (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : Ql C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (oD : K.space = frontier C)
    (hdim : Module.finrank ℝ E = 3) {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (hdC : d ⊆ frontier C)
    (hout : (frontier C \ d).Nonempty) :
    interior ((Subtype.val : frontier C → E) ⁻¹' d) =
      (Subtype.val : frontier C → E) ⁻¹' (d \ q) := by
  obtain ⟨p, hpC, hpd⟩ := hout
  obtain ⟨G, r, hG, hGC, hdG, _, hopen⟩ :=
    K.egh hK hC hcv hne oD
      (F := ℝ × ℝ) (by simpa [Module.finrank_prod] using hdim)
      ⟨p, hpC⟩ hd.isCompact hdC hpd
  have hint := hG.abRt hd hdG
  exact rmu hGC (hdG.trans sdiff_subset)
    sdiff_subset hopen (sdiff_subset.trans hdG) sdiff_subset hint
theorem gRf (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : Ql C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (oD : K.space = frontier C)
    (hdim : Module.finrank ℝ E = 3) {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (hdC : d ⊆ frontier C)
    (hout : (frontier C \ d).Nonempty) :
    c8 (ℝ × ℝ) (frontier C \ (d \ q)) q := by
  have hint := K.abRs hK hC hcv hne oD hdim hd hdC hout
  obtain ⟨n, P, hPi, hPe, hPq⟩ := hd.bIv
  have hdP : c8 (ℝ × ℝ) d (P.boundary ℝ) := by rwa [hPq]
  have m66 : interior ((Subtype.val : frontier C → E) ⁻¹' d) =
      (Subtype.val : frontier C → E) ⁻¹' (d \ P.boundary ℝ) := by rwa [hPq]
  have h := K.rmy hK hC hcv hne oD hdim
    P hPe hPi hdP hdC m66 hout
  rwa [hPq] at h
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.a3B
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E] {n : ℕ}
theorem abHx
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (hdim : Module.finrank ℝ E = 3)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices) (c : ℝ)
    (P : Polygon E (n + 3)) (hP : P.vH)
    (bOZ : Function.Injective P)
    (adi : P.boundary ℝ = K.space ∩ {x | A x = c}) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)) (t : Fin (N + 3) → ℝ)
      (b : ∀ i, gb7 K (Q (finRotate (N + 3) i))),
      Q.vH ∧ Function.Injective Q ∧
      Q.boundary ℝ = K.space ∩ {x | A x = c} ∧
      (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, ∃ s ∈ K.faces, s.card = 3 ∧
        Q.atc t i ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) ∧
      ∀ i (j : Bool),
        cMS (Q (finRotate (N + 3) i))
          (Q.atc t (if j then finRotate (N + 3) i else i)) ∈
            interior (b i).carrier := by
  classical
  obtain ⟨m, V, hV, hVi, hVP, _, b3D⟩ :=
    P.abHy hP bOZ K hK hpure
      A hA c adi.subset
  have hVS : V.boundary ℝ = K.space ∩ {x | A x = c} := hVP.trans adi
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    (LinearEquiv.ofFinrankEq E (Fin 3 → ℝ) (by simpa using hdim)).toContinuousLinearEquiv
  obtain ⟨M, C, L, J, ad5⟩ := V.abHz K hK hpure
    k9 abz (hVS.subset.trans inter_subset_left)
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _) coords
  have agu (i : Fin (m + 3)) : Nonempty (gb7 K (V i)) := by
    obtain ⟨hK0, fxD, hbound, hM, hMK, hzero, b3d, cWH,
      hconn, hC, hcv, cac, _, hdisj, hlocal, n8, hL, hrep, hJ, hJC, _⟩ := ad5 i
    let Z : Finset (E →ₗ[ℝ] ℝ) := Finset.univ.image (L i)
    refine ⟨{
      auxiliary := M i
      carrier := C i
      halfspaces := Z
      iYF := J i
      m4h := hK0
      m4i := fxD
      m4j := hbound
      m4k := hM
      m4l := hMK
      m4m := hzero
      pure := b3d
      m4n := cWH
      m4o := hconn
      compact := hC
      convex := hcv
      knw := cac
      m4p := hdisj
      m4q := hlocal
      m4r := n8
      m4s := Finset.image_nonempty.mpr Finset.univ_nonempty
      m4t := ?_
      m4u := ?_
      m4v := hJ
      m4w := hJC }⟩
    · intro B hB
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      exact hL j
    · rw [hrep]
      ext x
      constructor
      · intro hx B hB
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
        exact hx j
      · intro hx j
        exact hx (L i j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let v (i : Fin (m + 3)) : gb7 K (V i) := Classical.choice (agu i)
  let U (i : Fin (m + 3)) : Set E :=
    cMS (V i) ⁻¹' interior (v i).carrier
  have hU (i : Fin (m + 3)) : IsOpen (U i) :=
    isOpen_interior.preimage (cMS (V i)).continuous
  have dzT (i : Fin (m + 3)) : Convex ℝ (U i) :=
    (v i).convex.interior.affine_preimage (cMS (V i)).toAffineEquiv.toAffineMap
  have hVU (i : Fin (m + 3)) : V i ∈ U i := by
    change -V i + V i ∈ interior (v i).carrier
    simpa only [neg_add_cancel] using (v i).knw
  obtain ⟨α, β, ahw, _⟩ := V.abHA U hU dzT hVU
  have hα (i) := (ahw i).1
  have hβ (i) := (ahw i).2.1
  choose s hs hsc htri using b3D
  have dRF (i : Fin (m + 3)) :
      ∃ b : gb7 K (V.atc (fun _ => (1 / 2 : ℝ)) i),
        cMS (V.atc (fun _ => (1 / 2 : ℝ)) i) ''
          segment ℝ (V.atc α i) (V.atc β i) ⊆ interior b.carrier := by
    let q := V.atc (fun _ => (1 / 2 : ℝ)) i
    obtain ⟨M0, C0, Z0, J0, hK0, fxD, hbound, hM0, gXa, dZ0,
      b3d, cWH, hconn, _, _, hC0, knr, cac, hSC, _, hdisj,
      hlocal, n8, hZne, hZ, hrep, hJ0, hJC0, _⟩ :=
      K.abHC hK hpure k9 abz
        (hs i) (hsc i) (by
          rw [segment_eq_image_lineMap]
          exact isCompact_Icc.image AffineMap.lineMap_continuous)
        (convex_segment (V.atc α i) (V.atc β i))
        ((ahw i).2.2.2.2.2.trans (htri i)) (ahw i).2.2.2.2.1
        (cMS q) (by change -q + q = 0; exact neg_add_cancel q)
        isOpen_univ (subset_univ _) coords
    exact ⟨{
      auxiliary := M0
      carrier := C0
      halfspaces := Z0
      iYF := J0
      m4h := hK0
      m4i := fxD
      m4j := hbound
      m4k := hM0
      m4l := gXa
      m4m := dZ0
      pure := b3d
      m4n := cWH
      m4o := hconn
      compact := hC0
      convex := knr
      knw := cac
      m4p := hdisj
      m4q := hlocal
      m4r := n8
      m4s := hZne
      m4t := hZ
      m4u := hrep
      m4v := hJ0
      m4w := hJC0 }, hSC⟩
  choose abHD cxe using dRF
  let Q := V.c5Q
  let t := Polygon.cWI α β
  have ht (i) : t i ∈ Ioo (0 : ℝ) 1 := Polygon.iYG α β hα hβ i
  have hbody (k : Fin ((m + 3) * 2)) :
      ∃ b : gb7 K (Q (finRotate ((m + 3) * 2) k)),
        ∀ j : Bool, cMS (Q (finRotate ((m + 3) * 2) k))
          (Q.atc t (if j then finRotate ((m + 3) * 2) k else k)) ∈
            interior b.carrier := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · have hcenter : Q (finRotate ((m + 3) * 2) (finProdFinEquiv (i, (0 : Fin 2)))) =
          V.atc (fun _ => (1 / 2 : ℝ)) i := by
        simp only [Q, Polygon.knx, Polygon.kny,
          Polygon.atc]
      rw [hcenter]
      refine ⟨abHD i, ?_⟩
      intro j
      cases j
      · change cMS _ (Q.atc t (finProdFinEquiv (i, (0 : Fin 2)))) ∈ _
        rw [V.iYH]
        exact cxe i (mem_image_of_mem _ (left_mem_segment ℝ _ _))
      · change cMS _
          (Q.atc t (finRotate ((m + 3) * 2) (finProdFinEquiv (i, (0 : Fin 2))))) ∈ _
        rw [Polygon.knx, V.iYI]
        exact cxe i (mem_image_of_mem _ (right_mem_segment ℝ _ _))
    · have hcenter : Q (finRotate ((m + 3) * 2) (finProdFinEquiv (i, (1 : Fin 2)))) =
          V (finRotate (m + 3) i) := by
        simp only [Q, Polygon.knz, Polygon.knA]
      rw [hcenter]
      refine ⟨v (finRotate (m + 3) i), ?_⟩
      intro j
      cases j
      · change cMS _ (Q.atc t (finProdFinEquiv (i, (1 : Fin 2)))) ∈ _
        rw [V.iYI]
        exact (ahw i).2.2.2.1
      · change cMS _
          (Q.atc t (finRotate ((m + 3) * 2) (finProdFinEquiv (i, (1 : Fin 2))))) ∈ _
        rw [Polygon.knz, V.iYH]
        exact (ahw (finRotate (m + 3) i)).2.2.1
  choose b hb using hbody
  have hmarks (k : Fin ((m + 3) * 2)) : ∃ s ∈ K.faces, s.card = 3 ∧
      Q.atc t k ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    refine ⟨s i, hs i, hsc i, ?_⟩
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · rw [V.iYH]
      exact htri i ⟨α i, ⟨(hα i).1, (hα i).2.trans (by norm_num)⟩, rfl⟩
    · rw [V.iYI]
      exact htri i ⟨β i, ⟨(by linarith [(hβ i).1]), (hβ i).2⟩, rfl⟩
  have hex : ∃ (L : ℕ) (Q : Polygon E L) (t : Fin L → ℝ)
      (b : ∀ i, gb7 K (Q (finRotate L i))),
      3 ≤ L ∧ Q.vH ∧ Function.Injective Q ∧
      Q.boundary ℝ = K.space ∩ {x | A x = c} ∧
      (∀ i, t i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ i, ∃ s ∈ K.faces, s.card = 3 ∧
        Q.atc t i ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) ∧
      ∀ i (j : Bool), cMS (Q (finRotate L i))
        (Q.atc t (if j then finRotate L i else i)) ∈ interior (b i).carrier := by
    exact ⟨(m + 3) * 2, Q, t, b, by omega,
      (V.ri3 hV hVi).1, (V.ri3 hV hVi).2,
      V.abHE.trans hVS, ht, hmarks, hb⟩
  obtain ⟨L, Q, t, b, hL, hQ, hQi, hQS, ht, hmarks, hb⟩ := hex
  obtain ⟨N, rfl⟩ : ∃ N, L = N + 3 := ⟨L - 3, by omega⟩
  exact ⟨N, Q, t, b, hQ, hQi, hQS, ht, hmarks, hb⟩
end PoincareMT.aY.a3B
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qe E] {R D : Set E} {b : Cube ≃ₜ D}
noncomputable def aqk.ak6
    (T : aqk R D b) (s : Finset E) : Set E :=
  let : Fintype T.ambient.faces := T.finite.fintype
  (((T.ambient.m6 s).link (s.centroid ℝ id)).space ∩ R) ∪
    ((T.ambient.m6 s).space ∩ frontier R)
private theorem eEc
    (T : aqk R D b) (s : Finset E) :
    let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
    T.ad3 s ∩ D = (T.disk.m6 s).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  have hND : (T.ambient.m6 s).space ∩ D =
      (T.disk.m6 s).space := by
    simpa only [T.beI] using
      T.ambient.aQO T.disk T.aQa s
  ext x
  constructor
  · intro hx
    exact hND.subset ⟨hx.1.1, hx.2⟩
  · intro hx
    obtain ⟨hxN, hxD⟩ := hND.symm.subset hx
    exact ⟨⟨hxN, T.dZW hxD⟩, hxD⟩
private theorem m3L
    (T : aqk R D b) {s : Finset E}
    (hs : s ∈ T.disk.faces) :
    let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
    T.ak6 s ∩ D =
      ((T.disk.m6 s).link (s.centroid ℝ id)).space ∪
        ((T.disk.m6 s).space ∩ frontier R) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  let N := T.ambient.m6 s
  let L := T.disk.m6 s
  let cs := s.centroid ℝ id
  have hND : N.space ∩ D = L.space := by
    simpa only [T.beI] using
      T.ambient.aQO T.disk T.aQa s
  have hL : L ≤ N := T.ambient.bG0 T.disk T.aQa s
  have ace : (L.link cs).space = L.space ∩ (N.link cs).space :=
    SimplicialComplex.cEv N L hL cs
      (T.disk.bpt hs)
  have hNL : (N.link cs).space ⊆ N.space :=
    SimplicialComplex.zV (fun _ hf => hf.1)
  change (((N.link cs).space ∩ R) ∪ (N.space ∩ frontier R)) ∩ D =
    (L.link cs).space ∪ (L.space ∩ frontier R)
  ext x
  constructor
  · intro hx
    rcases hx.1 with hxL | hxF
    · exact Or.inl (ace.symm.subset ⟨hND.subset ⟨hNL hxL.1, hx.2⟩, hxL.1⟩)
    · exact Or.inr ⟨hND.subset ⟨hxF.1, hx.2⟩, hxF.2⟩
  · intro hx
    rcases hx with hxL | hxF
    · obtain ⟨hxD, hxN⟩ := ace.subset hxL
      have h := hND.symm.subset hxD
      exact ⟨Or.inl ⟨hxN, T.dZW h.2⟩, h.2⟩
    · have h := hND.symm.subset hxF.1
      exact ⟨Or.inr ⟨h.1, hxF.2⟩, h.2⟩
variable [FiniteDimensional ℝ E]
theorem aqk.gbp
    (T : aqk R D b)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    {s : Finset E} (hs : s ∈ T.disk.faces) (hcard : s.card = 2) :
    ∃ a z : E, a ≠ z ∧ c8 ℝ (T.ad3 s ∩ D) {a, z} ∧
      T.ak6 s ∩ D = {a, z} := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  let : Fintype T.boundary.faces := (T.finite.subset T.boundary_le).fintype
  let N := T.ambient.m6 s
  let L := T.disk.m6 s
  let B := T.boundary.m6 s
  let cs := s.centroid ℝ id
  have hzero : T.ad3 s ∩ D = L.space := eEc T s
  have lW : T.ak6 s ∩ D =
      (L.link cs).space ∪ (L.space ∩ frontier R) := m3L T hs
  have hLN : L.space ⊆ N.space := SimplicialComplex.zV
    (T.ambient.bG0 T.disk T.aQa s)
  have hbound : ∀ v ∈ T.disk.faces, v.card ≤ 2 + 1 := fun _ hv => T.cE2 hv
  by_cases hsF : s ∈ T.boundary.faces
  · have fq : convexHull ℝ (s : Set E) ⊆ frontier R :=
      (T.boundary.convexHull_subset_space hsF).trans T.bh4.subset
    obtain ⟨t, ht, hst, htc, hunique⟩ :=
      T.riz kZ hs hcard fq
    have hpair := T.disk.gRH
      hbound hs ht hcard htc hst hunique
    have agh : ∀ v ∈ T.disk.faces, v ∈ T.boundary.faces → s ⊆ v → v = s := by
      intro v hvD hvF hsv
      by_contra aZy
      have hlt := Finset.card_lt_card (hsv.ssubset_of_ne (Ne.symm aZy))
      have hle := T.cE2 hvD
      have hvc : v.card = 3 := by omega
      exact T.ei5 kZ hvD hvc hvF
    have kS : L.space ∩ B.space = {cs} :=
      T.ambient.mP1
        T.disk T.boundary T.aQa T.boundary_le hs hsF agh
    have hNF : N.space ∩ frontier R = B.space := by
      simpa only [T.bh4] using
        T.ambient.aQO T.boundary T.boundary_le s
    have cW : L.space ∩ frontier R = {cs} := by
      calc
        L.space ∩ frontier R = L.space ∩ (N.space ∩ frontier R) := by
          rw [← inter_assoc, inter_eq_left.mpr hLN]
        _ = {cs} := by rw [hNF, kS]
    have hne : cs ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : T.disk.faces) = ⟨t, ht⟩ := T.disk.aGt he
      have hst' : s = t := congrArg Subtype.val heq
      rw [hst', htc] at hcard
      omega
    refine ⟨cs, t.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.2.1
    · rw [lW, hpair.2.2, cW]
      ext x
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
  · have bYT : N.space ⊆ interior R := T.e4m hs hsF
    have hcs : cs ∈ N.space := N.vertices_subset_space
      (T.ambient.blJ (T.aQa hs))
    have nZ : (convexHull ℝ (s : Set E) ∩ interior R).Nonempty :=
      ⟨cs, s.centroid_mem_convexHull (T.disk.nonempty_of_mem_faces hs), bYT hcs⟩
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
      T.riA kZ hs hcard nZ
    have hpair := T.disk.dgQ
      hbound hs ht hu hcard htc huc hst hsu htu k9
    have ace := T.disk.ef6
      hbound hs ht hu hcard htc huc hst hsu k9
    have cW : L.space ∩ frontier R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hx.2.2 (bYT (hLN hx.1))
    have hne : t.centroid ℝ id ≠ u.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : T.disk.faces) = ⟨u, hu⟩ := T.disk.aGt he
      exact htu (congrArg Subtype.val heq)
    refine ⟨t.centroid ℝ id, u.centroid ℝ id, hne, ?_, ?_⟩
    · rw [hzero]
      exact hpair.1
    · rw [lW, ace, cW, union_empty]
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
open scoped Topology
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "Cube" => closedBall (0 : V2) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qe E]
  {R D : Set E} {b : Cube ≃ₜ D}
theorem aqk.gbu
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    (p : T.disk.vertices) {s t : Finset E} (hps : (p : E) ∈ s)
    (hs : s ∈ T.disk.faces) (hscard : s.card = 2)
    (ht : t ∈ T.ambient.faces) (htcard : t.card = 3) (hst : s ⊆ t)
    (nZ : (convexHull ℝ (t : Set E) ∩ interior T.ambient.space).Nonempty)
    (A : V →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hzero : ∀ x ∈ t, A ((T.aB3 p).chart x) = 0) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∧
      v.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∧
      A ((T.aB3 p).chart (u.centroid ℝ id)) < 0 ∧
      0 < A ((T.aB3 p).chart (v.centroid ℝ id)) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let H := (T.aB3 p).chart
  obtain ⟨x, hxt, aga⟩ :=
    (convex_convexHull ℝ (t : Set E)).cwx
      isOpen_interior nZ
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, huv⟩ :=
    T.ambient.iYy T.finite ht
      (htcard.trans h3.symm) hxt aga
  have b3F : u.card = 4 := by simpa only [h3] using huc
  have bY2 : v.card = 4 := by simpa only [h3] using hvc
  have ab8 {w : Finset E} (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w ∈ (T.ambient.jZ p).faces := by
    exact ⟨hw, by simpa only [Finset.insert_eq_of_mem (htw (hst hps))] using hw⟩
  have hsign := (T.bBx p).cWc
    (H.injOn.mono (T.bKr p)) (ab8 ht Subset.rfl)
    (ab8 hu htu) (ab8 hv htv)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using b3F)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using bY2)
    htu htv huv A hA hzero
  have hmark {w : Finset E} (hw : w ∈ T.ambient.faces)
      (htw : t ⊆ w) (hwc : w.card = 4) :
      w.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space := by
    apply T.ambient.gWx (T.aQa hs) hw (hst.trans htw)
    intro he
    rw [he] at hscard
    omega
  rcases hsign with h | h
  · exact ⟨u, hu, v, hv, htu, htv, b3F, bY2, hmark hu htu b3F,
      hmark hv htv bY2, h.1, h.2⟩
  · exact ⟨v, hv, u, hu, htv, htu, bY2, b3F, hmark hv htv bY2,
      hmark hu htu b3F, h.2, h.1⟩
theorem aqk.m3Q
    (T : aqk R D b) (h3 : Module.finrank ℝ E = 3)
    (kZ : ∀ x : Cube, (b x : E) ∈ frontier R ↔ (x : V2) ∈ sphere 0 1)
    (p : T.disk.vertices) {s t : Finset E} (hps : (p : E) ∈ s)
    (hs : s ∈ T.disk.faces) (hscard : s.card = 2)
    (ht : t ∈ T.disk.faces) (htcard : t.card = 3) (hst : s ⊆ t) :
    let : Fintype T.ambient.faces := T.finite.fintype
    ∃ u ∈ T.ambient.faces, ∃ v ∈ T.ambient.faces,
      t ⊆ u ∧ t ⊆ v ∧ u.card = 4 ∧ v.card = 4 ∧
      u.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∩ R ∧
      v.centroid ℝ id ∈ ((T.ambient.m6 s).link
        (s.centroid ℝ id)).space ∩ R ∧
      ((T.aB3 p).chart (u.centroid ℝ id)).2 < 0 ∧
      0 < ((T.aB3 p).chart (v.centroid ℝ id)).2 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let H := (T.aB3 p).chart
  have hsubset : convexHull ℝ (t : Set E) ⊆ R :=
    (T.disk.convexHull_subset_space ht).trans (T.beI.subset.trans T.dZW)
  have hnonempty : (convexHull ℝ (t : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (T.disk.nonempty_of_mem_faces ht)).convexHull
  obtain ⟨x, hxt⟩ := hnonempty
  have hzero : ∀ y ∈ t, (H y).2 = 0 := by
    intro y hy
    have bcP : t ∈ (T.ambient.jZ p).faces :=
      ⟨T.aQa ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using T.aQa ht⟩
    have hyH := T.bKr p ((T.ambient.jZ p).subset_space bcP hy)
    have hyD := T.beI.subset (T.disk.subset_space ht hy)
    rcases (T.aB3 p).model with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact (hd y hyH).mp hyD
    · exact ((hd y hyH).mp hyD).2
  let A : V →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  have hA : A.linear ≠ 0 := by
    intro he
    have h := congrArg (fun m : V →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    change (1 : ℝ) = 0 at h
    exact one_ne_zero h
  obtain ⟨u, hu, v, hv, htu, htv, huc, hvc, hum, hvm, hun, hvp⟩ :=
    T.gbu h3 p hps hs hscard (T.aQa ht) htcard hst
      ⟨x, hxt, T.cWG (hsubset hxt)⟩ A hA hzero
  have lU := T.e4m ht (T.ei5 kZ ht htcard)
  have hmark {w : Finset E} (hw : w ∈ T.ambient.faces) (htw : t ⊆ w) :
      w.centroid ℝ id ∈ R := by
    apply interior_subset (lU ?_)
    exact SimplicialComplex.zV (T.ambient.a04 htw)
      ((T.ambient.m6 w).vertices_subset_space
        (T.ambient.blJ hw))
  exact ⟨u, hu, v, hv, htu, htv, huc, hvc, ⟨hum, hmark hu htu⟩,
    ⟨hvm, hmark hv htv⟩, hun, hvp⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
local notation "I-" => Icc (-1 : ℝ) 0
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem gWy {N Q B : Set E} (a : Bool → E)
    (hN : c8 (ℝ × ℝ) N Q)
    (hB : c8 ℝ B {a false, a true}) (ha : a false ≠ a true)
    (f : E → ℝ) (hf : ContinuousOn f N)
    (hzero : N ∩ {x | f x = 0} = B)
    (ajO : Q ∩ {x | f x = 0} = {a false, a true})
    (F : Bool → ℝ → E) (hF : ∀ i, fF (F i) I)
    (hi : ∀ i, InjOn (F i) I) (hFa : ∀ i, F i 0 = a i)
    (hFQ : ∀ i, F i '' I ⊆ Q)
    (hdis : Disjoint (F false '' I) (F true '' I))
    (bxp : ∀ i t, t ∈ I → (0 ≤ f (F i t) ↔ 0 ≤ t))
    (j0s : ∀ i t, t ∈ I → (f (F i t) ≤ 0 ↔ t ≤ 0)) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.f8 ∧
      (∀ x : B, (H ⟨((x : E), 0), x.property, by norm_num⟩ : E) = x) ∧
      (∀ i (t : I), (H ⟨(a i, (t : ℝ)), by
        refine ⟨hB.1 ?_, t.property⟩
        cases i <;> simp⟩ : E) = F i t) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)), (H x : E) ∈ Q ↔
        (x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨
          (x : E × ℝ).2 ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ x : (B ×ˢ I : Set (E × ℝ)), 0 ≤ f (H x) ↔ 0 ≤ (x : E × ℝ).2) ∧
      ∀ x : (B ×ˢ I : Set (E × ℝ)), f (H x) ≤ 0 ↔ (x : E × ℝ).2 ≤ 0 := by
  let Nm := N ∩ {x | f x ≤ 0}
  let Np := N ∩ {x | 0 ≤ f x}
  let Qm := Q ∩ {x | f x ≤ 0}
  let Qp := Q ∩ {x | 0 ≤ f x}
  have hBN : B ⊆ N := fun _ hx => (hzero.symm.subset hx).1
  have aQp : ∀ x ∈ B, f x = 0 := fun _ hx => (hzero.symm.subset hx).2
  have hBQ : B ∩ Q = {a false, a true} := by
    apply Subset.antisymm
    · exact fun x hx => ajO.subset ⟨hx.2, aQp x hx.1⟩
    · intro x hx
      have hz := ajO.symm.subset hx
      exact ⟨hzero.subset ⟨hN.1 hz.1, hz.2⟩, hz.1⟩
  have hm : ∃ x ∈ Q, f x < 0 := by
    refine ⟨F false (-1), hFQ false ⟨-1, by norm_num, rfl⟩, ?_⟩
    exact lt_of_not_ge (fun h => by
      have := (bxp false (-1) (by norm_num)).mp h
      norm_num at this)
  have hp : ∃ x ∈ Q, 0 < f x := by
    refine ⟨F false 1, hFQ false ⟨1, by norm_num, rfl⟩, ?_⟩
    exact lt_of_not_ge (fun h => by
      have := (j0s false 1 (by norm_num)).mp h
      norm_num at this)
  have ahw := hN.eiy f hf hB ha hzero ajO hm hp
  obtain ⟨U, V, hU, hV, hUV, _⟩ := hN.b3g
    (ajO.symm.subset (Or.inl rfl)).1 (ajO.symm.subset (Or.inr rfl)).1 ha
  have apy := gUm hU hV hUV f
    (hf.mono hN.1) ajO hm hp
  have hBm : B ∩ Qm = {a false, a true} := by
    ext x
    constructor
    · exact fun hx => hBQ.subset ⟨hx.1, hx.2.1⟩
    · intro hx
      have h := hBQ.symm.subset hx
      exact ⟨h.1, h.2, (aQp x h.1).le⟩
  have hBp : B ∩ Qp = {a false, a true} := by
    ext x
    constructor
    · exact fun hx => hBQ.subset ⟨hx.1, hx.2.1⟩
    · intro hx
      have h := hBQ.symm.subset hx
      exact ⟨h.1, h.2, (aQp x h.1).ge⟩
  have hI := aa2 (show (0 : ℝ) < 1 by norm_num)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  have gWX : I+ ⊆ I := fun _ hx => ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩
  have hFp (i : Bool) : fF (F i) I+ := by
    rw [← hKI]
    exact (hF i).restrict K hK (hKI.subset.trans gWX)
  let r : ℝ →ᴬ[ℝ] ℝ := -(ContinuousAffineMap.id ℝ ℝ)
  have hr : fF r I+ := ⟨K, hK, hKI, K.wY r⟩
  have hrI : MapsTo r I+ I := by
    intro t ht
    change -t ∈ I
    constructor <;> linarith [ht.1, ht.2]
  let Fm : Bool → ℝ → E := fun i t => F i (-t)
  have hFm (i : Bool) : fF (Fm i) I+ := (hF i).comp hr hrI
  have him (i : Bool) : InjOn (Fm i) I+ := by
    intro x hx y hy hxy
    exact neg_injective (hi i (hrI hx) (hrI hy) hxy)
  have hFpm (i : Bool) : F i '' I+ ⊆ Qp := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hFQ i ⟨t, gWX ht, rfl⟩, (bxp i t (gWX ht)).mpr ht.1⟩
  have hFmm (i : Bool) : Fm i '' I+ ⊆ Qm := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hFQ i ⟨-t, hrI ht, rfl⟩,
      (j0s i (-t) (hrI ht)).mpr (neg_nonpos.mpr ht.1)⟩
  have rhV (i : Bool) : Fm i '' I+ ⊆ F i '' I := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, hrI ht, rfl⟩
  have hNmp : c8 (ℝ × ℝ) Nm (B ∪ Qm) := by
    simpa only [union_comm] using ahw.1
  obtain ⟨P, hP, hP0, hPF, hPQ, hPB⟩ := mKT a hB ha
    ahw.2 apy.2 hBp (show (0 : ℝ) < 1 by norm_num) F hFp
    (fun i => (hi i).mono gWX) hFa hFpm
    (hdis.mono (image_mono gWX) (image_mono gWX))
  obtain ⟨M, hM, hM0, hMF, hMQ, hMB⟩ := mKT a hB ha
    hNmp apy.1 hBm (show (0 : ℝ) < 1 by norm_num) Fm hFm him
    (by intro i; simpa only [Fm, neg_zero] using hFa i) hFmm
    (hdis.mono (rhV false) (rhV true))
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have mEO := hB.prod (aa2 (show (-1 : ℝ) < 0 by norm_num))
  have abFp := mEO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := abFp
  have hj : fF j (B ×ˢ I-) :=
    ⟨L, hL, hLs, L.wY j⟩
  have hji : InjOn j (B ×ˢ I-) := by
    intro x _ y _ h
    change (x.1, -x.2) = (y.1, -y.2) at h
    have fO := congrArg (fun z : E × ℝ => z.1) h
    have kJ := congrArg (fun z : E × ℝ => z.2) h
    apply Prod.ext
    · exact fO
    · exact neg_injective kJ
  have brG : j '' (B ×ˢ I-) = B ×ˢ I+ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ I+
      constructor <;> linarith [hy.2.1, hy.2.2]
    · rintro ⟨hx, ht⟩
      refine ⟨(x.1, -x.2), ⟨hx, ?_⟩, ?_⟩
      · constructor <;> linarith [ht.1, ht.2]
      · change (x.1, - -x.2) = x
        simp only [neg_neg, Prod.mk.eta]
  have dsY := hj.akI hji
  rw [brG] at dsY
  obtain ⟨J, hJ, aPL⟩ := dsY
  let M' := J.trans M
  have hM' : M'.f8 := hJ.trans hM
  have iYd (x : B) : (M' ⟨((x : E), 0), x.property, by norm_num⟩ : E) = x := by
    have heq : J ⟨((x : E), 0), x.property, by norm_num⟩ =
        ⟨((x : E), 0), x.property, by norm_num⟩ := by
      apply Subtype.ext
      rw [aPL]
      change ((x : E), -(0 : ℝ)) = ((x : E), 0)
      rw [neg_zero]
    change (M (J _) : E) = x
    rw [heq]
    exact hM0 x
  have m3y (x : (B ×ˢ I- : Set (E × ℝ))) :
      (M' x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    change (M (J x) : E) ∈ B ↔ _
    rw [hMB, aPL]
    change -(x : E × ℝ).2 = 0 ↔ _
    exact neg_eq_zero
  have hM'Q (x : (B ×ˢ I- : Set (E × ℝ))) :
      (M' x : E) ∈ Qm ↔ (x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨
        (x : E × ℝ).2 = -1 := by
    change (M (J x) : E) ∈ Qm ↔ _
    rw [hMQ, aPL]
    change _ ∨ -(x : E × ℝ).2 = 1 ↔ _
    exact or_congr Iff.rfl (by constructor <;> intro h <;> linarith)
  have adq (x : (B ×ˢ I- : Set (E × ℝ))) :
      (x : E × ℝ) ∈ B ×ˢ I+ ↔ (M' x : E) ∈ Np := by
    have hx0 : (x : E × ℝ) ∈ B ×ˢ I+ ↔ (x : E × ℝ).2 = 0 := by
      constructor
      · exact fun h => le_antisymm x.property.2.2 h.2.1
      · intro h
        exact ⟨x.property.1, by rw [h]; norm_num⟩
    rw [hx0, ← m3y]
    constructor
    · exact fun h => ⟨hBN h, (aQp _ h).ge⟩
    · exact fun h => hzero.subset ⟨h.1, le_antisymm (M' x).property.2 h.2⟩
  have hagree (x : E × ℝ) (hmx : x ∈ B ×ˢ I-) (hpx : x ∈ B ×ˢ I+) :
      (M' ⟨x, hmx⟩ : E) = P ⟨x, hpx⟩ := by
    have ht : x.2 = 0 := le_antisymm hmx.2.2 hpx.2.1
    have hx : x = (x.1, 0) := Prod.ext rfl ht
    have hxM : (⟨x, hmx⟩ : (B ×ˢ I- : Set (E × ℝ))) =
        ⟨(x.1, 0), hmx.1, by norm_num⟩ := Subtype.ext hx
    have hxP : (⟨x, hpx⟩ : (B ×ˢ I+ : Set (E × ℝ))) =
        ⟨(x.1, 0), hpx.1, by norm_num⟩ := Subtype.ext hx
    rw [hxM, hxP]
    exact (iYd ⟨_, hmx.1⟩).trans (hP0 ⟨_, hpx.1⟩).symm
  obtain ⟨G, hG, hGM, hGP⟩ := Homeomorph.a8h M' P hM' hP adq hagree
  have hsource : (B ×ˢ I-) ∪ (B ×ˢ I+) = B ×ˢ I := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
      · exact ⟨h.1, (by norm_num : (-1 : ℝ) ≤ 0).trans h.2.1, h.2.2⟩
    · intro h
      exact (le_total x.2 0).elim
        (fun ht => Or.inl ⟨h.1, h.2.1, ht⟩) (fun ht => Or.inr ⟨h.1, ht, h.2.2⟩)
  have htarget : Nm ∪ Np = N := by
    ext x
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      exact (le_total (f x) 0).elim (fun ht => Or.inl ⟨h, ht⟩) (fun ht => Or.inr ⟨h, ht⟩)
  let H := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr htarget))
  have hH : H.f8 := hG.setCongr hsource htarget
  have cV0 (x : (B ×ˢ I- : Set (E × ℝ))) :
      (H ⟨x, hsource.subset (Or.inl x.property)⟩ : E) = M' x := hGM x
  have cWw (x : (B ×ˢ I+ : Set (E × ℝ))) :
      (H ⟨x, hsource.subset (Or.inr x.property)⟩ : E) = P x := hGP x
  have mEL := H.aH0 M'
    (fun _ hx => hsource.subset (Or.inl hx)) inter_subset_left
    (fun x => Subtype.ext (cV0 x))
  have baD := H.aH0 P
    (fun _ hx => hsource.subset (Or.inr hx)) inter_subset_left
    (fun x => Subtype.ext (cWw x))
  refine ⟨H, hH, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (cWw ⟨((x : E), 0), x.property, by norm_num⟩).trans (hP0 x)
  · intro i t
    have hai : a i ∈ B := by apply hB.1; cases i <;> simp
    by_cases ht : 0 ≤ (t : ℝ)
    · exact (cWw ⟨(a i, (t : ℝ)), hai, ht, t.property.2⟩).trans
        (hPF i ⟨t, ht, t.property.2⟩)
    · have ht' : (t : ℝ) ≤ 0 := (lt_of_not_ge ht).le
      have hneg : -(t : ℝ) ∈ I+ := ⟨neg_nonneg.mpr ht', by linarith [t.property.1]⟩
      have hJt : J ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩ =
          ⟨(a i, -(t : ℝ)), hai, hneg⟩ := Subtype.ext (aPL _)
      have dIB : (M' ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩ : E) = F i t := by
        change (M (J ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩) : E) = F i t
        rw [hJt]
        simpa only [Fm, neg_neg] using hMF i ⟨-(t : ℝ), hneg⟩
      exact (cV0 ⟨(a i, (t : ℝ)), hai, t.property.1, ht'⟩).trans dIB
  · intro x
    by_cases ht : 0 ≤ (x : E × ℝ).2
    · let xp : (B ×ˢ I+ : Set (E × ℝ)) := ⟨x, x.property.1, ht, x.property.2.2⟩
      rw [cWw xp]
      have hmem : (P xp : E) ∈ Q ↔ (P xp : E) ∈ Qp :=
        ⟨fun h => ⟨h, (P xp).property.2⟩, And.left⟩
      rw [hmem, hPQ]
      change ((x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨ (x : E × ℝ).2 = 1) ↔ _ ∨
        (x : E × ℝ).2 = -1 ∨ (x : E × ℝ).2 = 1
      have hn : (x : E × ℝ).2 ≠ -1 := by linarith
      simp only [hn, false_or]
    · have ht' : (x : E × ℝ).2 ≤ 0 := (lt_of_not_ge ht).le
      let xm : (B ×ˢ I- : Set (E × ℝ)) := ⟨x, x.property.1, x.property.2.1, ht'⟩
      rw [cV0 xm]
      have hmem : (M' xm : E) ∈ Q ↔ (M' xm : E) ∈ Qm :=
        ⟨fun h => ⟨h, (M' xm).property.2⟩, And.left⟩
      rw [hmem, hM'Q]
      change ((x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨ (x : E × ℝ).2 = -1) ↔ _ ∨
        (x : E × ℝ).2 = -1 ∨ (x : E × ℝ).2 = 1
      have hn : (x : E × ℝ).2 ≠ 1 := by linarith
      simp only [hn, or_false]
  · intro x
    have h := baD x
    change ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 ∈ I+) ↔
      ((H x : E) ∈ N ∧ 0 ≤ f (H x)) at h
    simpa only [mem_Icc, x.property.1, x.property.2.2, (H x).property,
      true_and, and_true] using h.symm
  · intro x
    have h := mEL x
    change ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 ∈ I-) ↔
      ((H x : E) ∈ N ∧ f (H x) ≤ 0) at h
    simpa only [mem_Icc, x.property.1, x.property.2.1, (H x).property,
      true_and] using h.symm
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qe E] {R D : Set E} {b : closedBall (0 : V2) 1 ≃ₜ D}
noncomputable def aqk.aV1
    (T : aqk R D b) (p : T.disk.vertices) : Set E :=
  let : Fintype T.disk.faces := (T.finite.subset T.aQa).fintype
  (T.disk.m6 {(p : E)}).space
structure iYa
    (T : aqk R D b) where
  map : T.disk.vertices → E × ℝ → E
  afd : ∀ p, fF (map p) (T.aV1 p ×ˢ I)
  injective : ∀ p, InjOn (map p) (T.aV1 p ×ˢ I)
  image_eq : ∀ p, map p '' (T.aV1 p ×ˢ I) = T.ad3 {(p : E)}
  central : ∀ p x, x ∈ T.aV1 p → map p (x, 0) = x
  proper : ∀ p x, x ∈ T.aV1 p ×ˢ I →
    (map p x ∈ frontier R ↔ x.1 ∈ frontier R)
  agrees : ∀ p q x, x ∈ (T.aV1 p ∩ T.aV1 q) ×ˢ I →
    map p x = map q x
  cEu : ∀ p q,
    map p '' ((T.aV1 p ∩ T.aV1 q) ×ˢ I) =
      T.ad3 {(p : E)} ∩ T.ad3 {(q : E)}
end PoincareMT.aY.afP
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rhG
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    (hq : q ∈ closure ((K.space ∩ {x | A x = 0}) \ {q}))
    {β : ℝ} (hβ : 0 < β)
    (hreg : ∀ z ∈ K.vertices, z ≠ q → A z < 0 ∨ β < A z) :
    Nonempty (gbO K.space A q β) := by
  classical
  obtain ⟨upper, T, R, J, C, hC, hJ, hJR, kL, aFu, kS,
      ads, abEx, du3, j4, ajO, hpos,
      _, ju, acR, hbase⟩ :=
    K.abEy hK hpure A hqK hAq hq hβ hreg
  exact ⟨{
    anr := hβ
    cWE := K.vertices_subset_space hqK
    cpV := hAq
    upper := upper
    collar := T
    residual := R
    b3I := J
    chart := C
    bG9 := hC
    cpW := hJ
    cpX := hJR
    cover := kL
    cWF := aFu
    avx_contact := kS
    rhH := (K.jZ q).space ∩ {x | A x = β}
    rhI := (K.link q).space ∩ {x | A x = β}
    abEz := ads
    abEA := abEx
    cE1 := du3
    bzr := j4
    cpY := ajO
    bVb := hpos
    height := ju
    bottom := acR
    du4 := hbase }⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abSl {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hinter : closure U ∩ closure V = d)
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : c8 ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : Ql D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    c8 ((ℝ × ℝ) × ℝ)
      (closure ((frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) \
        closure V ×ˢ {1})) ((b ∪ c) ×ˢ {1}) := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  have gba : closure U ⊆ D := hUD.trans interior_subset
  have eDW : closure V ⊆ D := hVD.trans interior_subset
  have dHR : closure U ⊆ Vᶜ := by
    intro x hxU hxV
    have hxd : x ∈ d := hinter.subset ⟨hxU, subset_closure hxV⟩
    have hxf : x ∈ frontier V := hVf.symm.subset (Or.inr hxd)
    exact hxf.2 (hV.interior_eq.symm ▸ hxV)
  have cGu : closure V ⊆ Uᶜ := by
    intro x hxV hxU
    have hxd : x ∈ d := hinter.subset ⟨subset_closure hxU, hxV⟩
    have hxf : x ∈ frontier U := hUf.symm.subset (Or.inr hxd)
    exact hxf.2 (hU.interior_eq.symm ▸ hxU)
  have hsB : closure V ×ˢ {(1 : ℝ)} ⊆ S \ U ×ˢ {1} := by
    rintro x ⟨hxV, bTG⟩
    exact ⟨dgS eDW ⟨hxV, bTG⟩,
      fun hx => cGu hxV hx.1⟩
  have hOI : closure U ×ˢ {(1 : ℝ)} ⊆ S \ V ×ˢ {1} := by
    rintro x ⟨hxU, bTG⟩
    exact ⟨dgS gba ⟨hxU, bTG⟩,
      fun hx => dHR hxU hx.1⟩
  have hUb := hUB.prod_singleton (1 : ℝ)
  have hVb := hVB.prod_singleton (1 : ℝ)
  have hUi := hUE
  have hVi := hVE
  rw [union_prod] at hUb hVb hUi hVi
  have dYp : (b ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hbd]
  have e1R : (c ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hcd]
  have hsi : (closure V ×ˢ {(1 : ℝ)}) ∩ (S \ V ×ˢ {1}) =
      (c ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [kom hV eDW, hVf, union_prod]
  have hbo : (S \ U ×ˢ {(1 : ℝ)}) ∩ (closure U ×ˢ {1}) =
      (b ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [inter_comm, kom hU gba, hUf, union_prod]
  have hso : (closure V ×ˢ {(1 : ℝ)}) ∩ (closure U ×ˢ {1}) = d ×ˢ {1} := by
    rw [← inter_prod, inter_comm, hinter]
  have hcover : (S \ U ×ˢ {(1 : ℝ)}) ∪ (closure U ×ˢ {1}) = S := by
    rw [union_comm]
    exact kon gba
  have hinner : (closure V ×ˢ {(1 : ℝ)}) ∪ (S \ V ×ˢ {1}) = S :=
    kon eDW
  have hball := hUi.abSm hdim hUb hVb hVi
    (hc.prod_singleton (1 : ℝ)) (hb.prod_singleton (1 : ℝ))
    (hd.prod_singleton (1 : ℝ)) e1R dYp hsB hOI hsi hbo hso hcover hinner
    (prod_mono hVD Subset.rfl) K hK hD hcv hne hKD
  simpa only [union_prod, union_comm] using hball
end Set
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem abPc {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hd : c8 (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : c8 ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : c8 ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1})) :
    c8 ((ℝ × ℝ) × ℝ)
      (closure (closure V \ closure U) ×ˢ {(1 : ℝ)}) ((b ∪ c) ×ˢ {1}) := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  have hUD : closure U ⊆ D := (closure_mono hUV).trans (hVD.trans interior_subset)
  have eDW : closure V ⊆ D := hVD.trans interior_subset
  have hUb := hUB.prod_singleton (1 : ℝ)
  have hVb := hVB.prod_singleton (1 : ℝ)
  have hUi := hUE
  have hVo := hVE
  rw [union_prod] at hUb hVb hUi hVo
  have dYp : (b ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hbd]
  have e1R : (c ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hcd]
  have hsi : (closure U ×ˢ {(1 : ℝ)}) ∩ (S \ U ×ˢ {1}) =
      (b ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [kom hU hUD, hUf, union_prod]
  have hbo : (closure V ×ˢ {(1 : ℝ)}) ∩ (S \ V ×ˢ {1}) =
      (c ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [kom hV eDW, hVf, union_prod]
  have hso : (closure U ×ˢ {(1 : ℝ)}) ∩ (S \ V ×ˢ {1}) = d ×ˢ {1} :=
    rlY hV hUV hUD hUf hVf hbc hd.1
  have hcover : (closure V ×ˢ {(1 : ℝ)}) ∪ (S \ V ×ˢ {1}) = S :=
    kon eDW
  have hball := hVb.abPd hdim hVo hUb hUi
    (hb.prod_singleton (1 : ℝ)) (hc.prod_singleton (1 : ℝ))
    (hd.prod_singleton (1 : ℝ)) dYp e1R
    (prod_mono (closure_mono hUV) Subset.rfl)
    (sdiff_subset_sdiff_right (prod_mono hUV Subset.rfl)) hsi hbo hso
    hcover sdiff_subset (prod_mono hVD Subset.rfl)
  have hdiff : (closure V ×ˢ {(1 : ℝ)}) \ (closure U ×ˢ {1}) =
      (closure V \ closure U) ×ˢ {1} := by
    ext x
    simp only [mem_sdiff, mem_prod]
    tauto
  rw [hdiff, closure_prod_eq, isClosed_singleton.closure_eq] at hball
  simpa only [union_prod] using hball
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.abPg
    {s : Set E} {D : Set F} {e : s ≃ₜ frontier D} (he : e.f8)
    (hD : Ql D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) (A : E →ᵃ[ℝ] ℝ)
    (ajv : ∀ x ∈ s, A x = 0 →
      x ∈ closure (s ∩ {y | 0 < A y}) ∧
        x ∈ closure (s ∩ {y | A y < 0})) :
    ∀ x ∈ s ∩ {y | A y = 0}, x ∈ closure ((s ∩ {y | A y = 0}) \ {x}) := by
  classical
  obtain ⟨K, hK, hKs, aRQ, _, _, hconn⟩ :=
    he.m6w hD hcv hne hdim A
  have hacc : ∀ p ∈ K.vertices, A p = 0 →
      p ∈ closure ((K.space ∩ {y | A y = 0}) \ {p}) := by
    intro p hp hpA
    obtain ⟨hpos, hneg⟩ := ajv p (hKs.subset (K.vertices_subset_space hp)) hpA
    have h := K.rlW hK hp A (hconn p hp)
      (by simpa only [hKs, hpA] using hpos)
      (by simpa only [hKs, hpA] using hneg)
    simpa only [hpA] using h
  intro x hx
  have hxK : x ∈ K.space ∩ {y | A y = 0} := ⟨hKs.symm.subset hx.1, hx.2⟩
  simpa only [hKs] using aRQ.abPh hacc hxK
theorem f8.abD8
    {s : Set E} {D : Set F} {e : s ≃ₜ frontier D} (he : e.f8)
    (hD : Ql D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hdim : Module.finrank ℝ F = 3) (A : E →ᵃ[ℝ] ℝ)
    (hpres : aP9 (s ∩ {x | A x = 0}) 0)
    (ajv : ∀ x ∈ s, A x = 0 →
      x ∈ closure (s ∩ {y | 0 < A y}) ∧
        x ∈ closure (s ∩ {y | A y < 0})) :
    asa (s ∩ {x | A x = 0}) :=
  hpres.abPi
    (he.abPg hD hcv hne hdim A ajv)
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E] [Qe E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.abO4
    {s : Set E} {C : Set F} {e : s ≃ₜ frontier C} (he : e.f8)
    (hC : Ql C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) (A : E →ᵃ[ℝ] ℝ)
    (P : Finset E) (hP : (P : Set E) ⊆ s) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = s ∧
      (P : Set E) ⊆ K.vertices ∧ K.aTV A ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, u.card = 3 ∧ t ⊆ u) ∧
      (∀ t ∈ K.faces, t.card = 2 →
        {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      ∀ p ∈ K.vertices, IsConnected (K.link p).space := by
  have hcopy := he
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := hcopy
  obtain ⟨D, hD, hDJ, hPD⟩ := J.e1E hJ P
    (hP.trans hJs.symm.subset)
  have hDs : D.space = s := hDJ.aaN.trans hJs
  have hlocal (x : D.space) : ∃ d q : Set E,
      c8 (ℝ × ℝ) d q ∧ d ⊆ D.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : D.space → E) ⁻¹' (d \ q)) := by
    obtain ⟨d, q, hd, hds, hx, hopen⟩ :=
      he.iMW hC hcv hne
        (V := ℝ × ℝ) (by simpa using hdim) ⟨x, hDs.subset x.property⟩
    refine ⟨d, q, hd, hds.trans hDs.symm.subset, hx, ?_⟩
    exact hopen.preimage (Homeomorph.setCongr hDs).continuous
  obtain ⟨K, hK, hKD, hKA, ac6⟩ :=
    D.m57 hD hlocal A
  have dgn : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine ⟨K, hK, hKD.aaN.trans hDs, hPD.trans hKD.c4S, hKA, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, htu, huc⟩ := K.gRE hK ac6 t ht
    exact ⟨u, hu, by simpa only [dgn] using huc, htu⟩
  · intro t ht htc
    have ace := K.gRF hK ac6 t ht
      (htc.trans dgn.symm)
    rw [K.a7d, htc] at ace
    exact ace
  · intro p hp
    have ace := K.iQg hK ac6 {p} hp
      (by simp [dgn])
    simpa only [Geometry.SimplicialComplex.aYo] using ace
end Homeomorph
end
